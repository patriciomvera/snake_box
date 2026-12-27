import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 9076734914359372414996) (lf 57349)) (node (lf 11745468587) (lf 918841539252813888) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 9371864809538799108124) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 1130512368188047382) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 4899020807) (lf 3178857) (lf 118758262538276) (lf 4899020807)) (node (lf 11363716799950764785684) (lf 1135024764781297750) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12396716473473078771788) (lf 7527136367765052981292) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1144046262788374702) (lf 1769595) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 810733704834072708) (lf 13691543628) (lf 936856481880997956) (lf 810733704834072708)) (node (lf 516157) (lf 131952938975276) (lf 516157) (lf 516157)) (node (lf 1117015867454570696) (lf 9371864822732938641460) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69826975031351) (lf 1071957875511640072) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692598437) (lf 1144006675268616232) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 136353133035596) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 1144050653250650190) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104999932092) (lf 1098955282677858316) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7305658333195195957270) (lf 1335443)) (node (lf 103365704237220) (lf 1144019866924638272) (lf 103365704237220) (lf 103365704237220)) (node (lf 99740291179273090748661770) (lf 7379481348182792060968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 137999850242086) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3162487) (lf 108862791794726) (lf 13624270987)) (node (lf 134702322458773) (lf 1135043458626453624) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 9298122878036193493036) (lf 14430134419) (lf 14430134419)) (node (lf 16175186152) (lf 6051162634893771505672) (lf 16175186152) (lf 16175186152))) (node (node (lf 1543675913) (lf 16107724912) (lf 9002947965552190685254) (lf 1543675913)) (node (lf 1466539) (lf 139649654702126) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 9371864823832450269238) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 9076689871766028861448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811084653856798556166) (lf 1116999921515298860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 123159664394326) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1130493675550572552) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 91268994875406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 127553416003606) (lf 11074084997)) (node (lf 131403384938639) (lf 1080976073842098252) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 9298059825442386935848) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764498567338) (lf 138003206406212) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774704907278172292) (lf 3441021) (lf 1107993272821661764) (lf 774704907278172292)) (node (lf 105015777091751) (lf 10469670940) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317907527) (lf 900815588220796974) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528306159701) (lf 666607518889443336) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12684861581) (lf 864780749122306076) (lf 1108004269548552272) (lf 12684861581)) (node (lf 12953559213) (lf 12214452278) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 9371909865326282195008) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554777) (lf 1098953083654602760) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8486322024707295297670) (lf 864790088998453300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 6715371533333206204444) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443580645) (lf 1130511268005314572) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 7674521155976508391444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 891813892295540772) (lf 4764852231)) (node (lf 7583834153) (lf 139651063988302) (lf 7583834153) (lf 7583834153)) (node (lf 100949364644900102929465358) (lf 9372026945722454507560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 1130538759688732742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 13087604776) (lf 127555697737832) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 117659019165736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 9372026949020989390894) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 90169080578056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 303139) (lf 810740302842593320) (lf 134154915053676) (lf 303139)) (node (lf 12953575607) (lf 138551351017536) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 1080976068271784012) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 7305649320498383061004) (lf 1024123) (lf 1024123))) (node (node (lf 128105521160359) (lf 864791194952532022) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 9297969746852769595420) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1130537656418992142) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 936849887495585812) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 14496727060) (lf 1106053)) (node (lf 15772016811) (lf 105558753960000) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 1144000075715428380) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 1130534358420930582) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110512261111943) (lf 3342697) (lf 14496858148) (lf 110512261111943)) (node (lf 134702591025331) (lf 1135030262339436640) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178579145) (lf 9371810775139363586092) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 1130537662458789992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810733704834072708) (lf 639043) (lf 1044953873959944260) (lf 810733704834072708)) (node (lf 516147) (lf 98967723868206) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1080962874132299828) (lf 778323) (lf 778323)) (node (lf 136905775538391) (lf 7674728314962298044424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413499013) (lf 819749701120606252) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 14362001486) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1117024657037197396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529086) (lf 6051207674188580175886) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 872488965) (lf 3293509) (lf 12349259798) (lf 872488965)) (node (lf 103365704188044) (lf 1080973869248479267) (lf 103365704188044) (lf 103365704188044)) (node (lf 1053954476615417994) (lf 9297969753449839362088) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789159081) (lf 16845684774) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42333143932939) (lf 3342711) (lf 114360350015526) (lf 42333143932939)) (node (lf 9002839869819446395028) (lf 1144052854756982908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 9297969756748374245422) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175136976) (lf 6051171642093026263048) (lf 16175136976) (lf 16175136976))) (node (node (lf 18790662152) (lf 16912449603) (lf 1071975471858434118) (lf 18790662152)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 1126021967398977738) (lf 918839882737614912) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9372063017957968363702) (lf 936823496532164616) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96218610196615) (lf 1144021519279570988) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 139652339056726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 9076689875064563744782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 134150485868566) (lf 13221601413)) (node (lf 1071961176664260750) (lf 1144026468625399884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117504253868195217548) (lf 9150503887250951602216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 1130537660042870852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 1071965575314260038) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 136349911810076) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 918829987132964910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 7305586267904576503816) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237135) (lf 107212853329948) (lf 127557308317776) (lf 1237135)) (node (lf 12685058205) (lf 131953610063926) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 918844280381472840) (lf 14832738461) (lf 14832738461)) (node (lf 136905775325369) (lf 134149546344456) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241189) (lf 98966985932852) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 6420241642551826022428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 137998105411596) (lf 16443547813) (lf 16443547813)) (node (lf 3522835) (lf 7305649324896429572116) (lf 3522835) (lf 3522835)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 12349374500) (lf 9597689991)) (node (lf 3691421747) (lf 123158389325908) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 783720898397323308) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 1130531063778312272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013723795) (lf 13087653934) (lf 1108016362565845102) (lf 12013723795)) (node (lf 106115288719529) (lf 138549740404776) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191327264458147414166) (lf 819754093462863924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863540) (lf 7674593206973476683784) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1351843) (lf 918826688060915747) (lf 16510550134) (lf 1351843)) (node (lf 12819292335) (lf 13422461000) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 1144026463994544204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089211) (lf 101164465881100) (lf 2089211) (lf 2089211))) (node (node (lf 128104447385737) (lf 918834390481076278) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 9297978754052024352796) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1130512368053829652) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 1098979474081218580) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 9932996628) (lf 1597573)) (node (lf 3020201997) (lf 1008911876090257472) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 9298275991627431346204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 1130534359360454692) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812293645844612) (lf 3244397) (lf 1098968476817391652) (lf 900812293645844612)) (node (lf 103916265447589) (lf 1117024657037197347) (lf 103916265447589) (lf 103916265447589)) (node (lf 131955422757064) (lf 9371864818334892130348) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584211049) (lf 138005084799084) (lf 7584211049) (lf 7584211049))) (node (node (lf 5838921751) (lf 1597524) (lf 127556503011396) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 112161863598126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 9298167918430513791028) (lf 680011) (lf 680011)) (node (lf 140204444672183) (lf 9002893888271801679880) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412490009117514285188) (lf 918841537910636588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 16912449614) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9298276029010826690656) (lf 1876163) (lf 1876163)) (node (lf 140204310388959) (lf 7231862345302922264590) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 972891878788300822) (lf 1409392645)) (node (lf 3154436111) (lf 1135017070347386952) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 9371765736944066543656) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 16845832300) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 1044926380263669798) (lf 9887797121270128132100)) (node (lf 65424633159703) (lf 94568469331996) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 7527091332868290822190) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 9076437670186895654920) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 17047249022) (lf 9076843028238220197958) (lf 1286173)) (node (lf 8389140541) (lf 123157382692916) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 105558754050112) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 114358336749576) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059360903) (lf 900815593925050414) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 139653010145376) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 138003205914632) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1044953870336065550) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7305658340891777351716) (lf 7231862348606289805445)) (node (lf 4362461229) (lf 117660831105102) (lf 4362461229) (lf 4362461229)) (node (lf 990906280989720716) (lf 1080956277062484008) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792429613) (lf 16845930564) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1215997189164187654) (lf 3506559) (lf 1044949475108126800) (lf 1215997189164187654)) (node (lf 135801968418967) (lf 95668786282536) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 9371864819434403758126) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582389332) (lf 828752500516749320) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1826959) (lf 1008892084880957468) (lf 130855843250256) (lf 1826959)) (node (lf 16980091037) (lf 109964048269376) (lf 16980091037) (lf 16980091037)) (node (lf 6510338127) (lf 963880277192114248) (lf 6510338127) (lf 6510338127)) (node (lf 136904835801273) (lf 828743704692031500) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2751766537) (lf 1008905279020490804) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453701) (lf 6641611578635998052380) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1130494775464869902) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 90169885884436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 107763145932836) (lf 10134610055)) (node (lf 16308936883) (lf 138549404860500) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434569) (lf 7084360466799689891884) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 1130538760359821392) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1946329107) (lf 12215148598) (lf 7674737355146901635140) (lf 1946329107)) (node (lf 136902151184565) (lf 100067101294636) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798001593970114710) (lf 864790089736650804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 9002758780282980319240) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 1008898686447255592) (lf 135255500439656) (lf 29140078370853)) (node (lf 17114325167) (lf 136352864600136) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 9298276018015710412876) (lf 193520556818512) (lf 193520556818512)) (node (lf 68727329366077) (lf 936825695555420172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1044928033423917192) (lf 1080971125167358006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 9298023790048298139676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1130531059751780372) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 972885281584218132) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 7305649325995941199894) (lf 1597575)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 774711500521963560) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1130512369261789222) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3482023) (lf 972885282792177702) (lf 2885787659)) (node (lf 134702591025317) (lf 1135039060579942512) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1144008871808450604) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 16846274670) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282159239) (lf 15033720928) (lf 972891882009526342) (lf 12282159239)) (node (lf 2056381) (lf 123156980039726) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 8855337975369133785142) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 8560181037701221892104) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 1008900885470511148) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 16107044948) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 1130480481410842632) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 8781388847497343172622) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 1044953870872936470) (lf 4630683653)) (node (lf 91277957943849737030778894) (lf 112161125466188) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 900812290088566824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 891820483057057819) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3219847) (lf 891820490707484740) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 105563585773596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509764628) (lf 8855256906177794457646) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16309182643) (lf 828743704423596040) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606860) (lf 810737553593761820) (lf 134153707094086) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 139650057355316) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1116998268757901376) (lf 6241820701) (lf 6241820701)) (node (lf 1693419988264583272) (lf 14496628744) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715398561535624495238) (lf 1135002774548742190) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 138555109113976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130537656016338952) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 127552879132686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 8781397866791225835556) (lf 2617319431)) (node (lf 7583834159) (lf 136352529055822) (lf 7583834159) (lf 7583834159)) (node (lf 61028331806735) (lf 1116985074618368040) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 10940022812) (lf 13960151120) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 109962437656616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1135002771931168814) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641320629) (lf 8560027915313891016712) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1843393) (lf 1135014318951071772) (lf 1071984269159415912) (lf 1843393)) (node (lf 8523358271) (lf 117660629778496) (lf 8523358271) (lf 8523358271)) (node (lf 8523604047) (lf 9298239987019668127816) (lf 8523604047) (lf 8523604047)) (node (lf 9187586568371679461560) (lf 82472767504396) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101716168335525) (lf 1135014320561684532) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453641) (lf 8855220867485170778140) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 138003205963790) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 9076545763175022510100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 9002902910864219226148) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 1008923977362178134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 9371756731943835041836) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 138004682965102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687637) (lf 12885450816) (lf 9076689904751377694788) (lf 5704687637)) (node (lf 1116998273120780468) (lf 11543363628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930377) (lf 918833285667848244) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440148023) (lf 936849886690279432) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414891845003001860) (lf 1116985077504344104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 13690896460) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 139646433132622) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050138345532) (lf 118756651925516) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3154485291) (lf 1135014320695902262) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013061) (lf 918820091528314908) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 9933119508) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 108861583835156) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 114359142055956) (lf 90117)) (node (lf 11611234443) (lf 105558351306816) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 85767544750108) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 138003206029334) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 4899020805) (lf 3211625) (lf 1071975469576732708) (lf 4899020805)) (node (lf 11363716799950764670996) (lf 1144031964036055126) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12396716473473078771784) (lf 864785691690139692) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144046262788341934) (lf 2056408) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 85771907383428) (lf 13691805772) (lf 8781587035567761784900) (lf 85771907383428)) (node (lf 499763) (lf 136350985551916) (lf 499763) (lf 499763)) (node (lf 136354476007624) (lf 1116991671688085556) (lf 136354476007624) (lf 136354476007624)) (node (lf 65427854778423) (lf 1107986672530669576) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 99517145063557) (lf 783720904101576748) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 138552156323916) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1144052852273938510) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 9396125708) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597587) (lf 3178821) (lf 9076545764274534137878) (lf 1597587)) (node (lf 95119165653132) (lf 1144021520621748288) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772262603) (lf 783718699776720936) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1130534359494672422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 909820592747806859) (lf 3252619) (lf 8560226090190170095654) (lf 909820592747806859)) (node (lf 6936804533563976614036) (lf 1144050655733727352) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 9150666019036560490540) (lf 16309182611) (lf 16309182611)) (node (lf 132507124957392) (lf 7231754255613330292744) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 153933104447496) (lf 16644333688) (lf 9076734941847163109446) (lf 153933104447496)) (node (lf 2056371) (lf 100067638165556) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 100061195911222) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 108860778528776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120682653817520134) (lf 1135001675037114412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 131955757547606) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 972885281181564942) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 1098960780235997206) (lf 13221568645)) (node (lf 855780147877691534) (lf 1117004870861127756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 9371846801737359360040) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 1130531062973005892) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918820095354028164) (lf 3506557) (lf 13154844740) (lf 918820095354028164)) (node (lf 105015777091735) (lf 117658213859356) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 8855337970971087274030) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 8781316786604770230280) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14832345229) (lf 878307490923020316) (lf 14497218640) (lf 14832345229)) (node (lf 12953559197) (lf 12214501430) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 9150666030031676768320) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554745) (lf 9127690248) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 7379454319987958022172) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 1130512367516958732) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 82473304375316) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 118759605174308) (lf 2617434119)) (node (lf 1369155862459154472) (lf 117658683621460) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 100949364644900102929432590) (lf 9372062974519473537064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324271) (lf 13288562758) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 82814444134824463330082835) (lf 11544059948) (lf 1071984267011932264) (lf 82814444134824463330082835)) (node (lf 106115288719541) (lf 123156577386536) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 9298276001523035996206) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 828753600028393480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 819747502097350696) (lf 1769580) (lf 319523)) (node (lf 12953575599) (lf 139650862661696) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 963882476215369804) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 972867688861040652) (lf 1040507) (lf 1040507))) (node (node (lf 128104447402121) (lf 864791188510081078) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 9371756723147742019612) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 16845488142) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 118759605043220) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1044916484659019796) (lf 1138821)) (node (lf 8633859947400709554314) (lf 107215269298240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 1080949679992766492) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205353373736) (lf 1130537656955863062) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92368171745412) (lf 3391851) (lf 1044925280752042020) (lf 92368171745412)) (node (lf 99517816152213) (lf 1135030259721961539) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 7527172396562072010796) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 1130538761970434152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966516703364) (lf 1597518) (lf 118760410021956) (lf 98966516703364)) (node (lf 516123) (lf 100067235512366) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1116991671688134708) (lf 778315) (lf 778315)) (node (lf 136905775538359) (lf 972885280778911752) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229502117) (lf 864785697394393132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 15033172046) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1144046255204073556) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902398014) (lf 82472901722126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 7674728322658879438870) (lf 1409359877)) (node (lf 1433647) (lf 1080973874818842696) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 7527091329569755938856) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 138001864130628) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42333143932933) (lf 3375481) (lf 1044953871946678310) (lf 42333143932933)) (node (lf 9002857884217955877012) (lf 1144052852273938499) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 9371756733043346669614) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 6124958618387998687240) (lf 1990771) (lf 1990771))) (node (node (lf 18790645768) (lf 16913031292) (lf 1108004268877463622) (lf 18790645768)) (node (lf 4362575925) (lf 12080234548) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 7896125303430559924288) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968232630) (lf 8781587002582412951560) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005338443943) (lf 810743601377476654) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026930679425286276) (lf 131956428636256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 891787497707888648) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 108861181181966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 135249997512726) (lf 11074183301)) (node (lf 1071961176664227982) (lf 10939433038) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 936861435992506508) (lf 9298077839840896450600) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727060930605) (lf 1130538759554515012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707908) (lf 3408255) (lf 1107994372333289542) (lf 918828892453707908)) (node (lf 135802102669463) (lf 138548935098396) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248573974) (lf 8855355985369596788782) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867061) (lf 675614718144200712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1564823) (lf 89620667334684) (lf 1071971067906326608) (lf 1564823)) (node (lf 16980091061) (lf 136351656640566) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 8855355999663247949896) (lf 16980353181) (lf 16980353181)) (node (lf 136905641238745) (lf 135249057988616) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2751782921) (lf 107214463991860) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 7084324429206577840156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130534357749841932) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 972867689397911572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 7305793448880598712356) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 131952334995540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 8855220876281263800364) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 138002668814416) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 12080930868) (lf 15973417070) (lf 14161207443)) (node (lf 136902151184567) (lf 139649252048936) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571222) (lf 819754093865517108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117027414004498612) (lf 972868788104249352) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1368227) (lf 918826693899681832) (lf 15570141288) (lf 1368227)) (node (lf 1564855) (lf 117661166649416) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348688) (lf 9298122895628379537484) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 12349177868) (lf 2056435) (lf 2056435))) (node (node (lf 128105521160329) (lf 100066497560630) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 7379562406379015110684) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 118757188132884) (lf 16577847527) (lf 16577847527)) (node (lf 3227943) (lf 12349243412) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 130851816718356) (lf 1138823)) (node (lf 7315234853) (lf 1080969474624847936) (lf 7315234853) (lf 7315234853)) (node (lf 8560262138234951729288) (lf 9372080982320913285148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 16845668388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109962438189190) (lf 3309933) (lf 936849888703545382) (lf 109962438189190)) (node (lf 103916265447573) (lf 1117024659922944112) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430988) (lf 963864884029276204) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211025) (lf 2056300) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282159251) (lf 14362632278) (lf 13154222148) (lf 12282159251)) (node (lf 1564861) (lf 11677581358) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 9150666023434607001652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 107761266884616) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526037914533249156) (lf 94568939372588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 17046683726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 9298276037806919712880) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678942) (lf 7305649321597894688782) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 936831193113559062) (lf 2483134469)) (node (lf 7449468967) (lf 1144024267454660680) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 7527136365566029725736) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 138004682702958) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95118293049483) (lf 3506553) (lf 127554489745446) (lf 95118293049483)) (node (lf 11437260579116744491030) (lf 95667980976156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544200348022960848916) (lf 819750794927980590) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 78074452492296) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020865789331144716) (lf 774708756574732316) (lf 127556637229126) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 131953475846196) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1116998268757852224) (lf 6510321693) (lf 6510321693)) (node (lf 2039929) (lf 1044953869933412360) (lf 2039929) (lf 2039929))) (node (node (lf 127005875364007) (lf 1080959579020197934) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 136355548954736) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 1130531058946473992) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 118756786143246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3539285) (lf 972868789983297572) (lf 1105927)) (node (lf 7583686701) (lf 131948912164899) (lf 7583686701) (lf 7583686701)) (node (lf 44535523139655) (lf 1116985074618318888) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792233005) (lf 1130517868967493702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1216014781350232070) (lf 3539327) (lf 114361558204496) (lf 1216014781350232070)) (node (lf 135802505322663) (lf 98967321215016) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 1080959575597367342) (lf 122610110881991) (lf 122610110881991)) (node (lf 112434676557187077582389300) (lf 7231862342004387381256) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 122058542596238) (lf 1080971123422527516) (lf 134154378182736) (lf 122058542596238)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1080973869248577608) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933528) (lf 972858892767887372) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7046766629) (lf 1116991674574110772) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 6715398554930970476572) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1130511268139532302) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 7674593213570546450452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 972886382169604132) (lf 11208351879)) (node (lf 12282388627) (lf 138551552344148) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 7527082324569524437036) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 16846028880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1946329093) (lf 13087719478) (lf 972886384317087812) (lf 1946329093)) (node (lf 136901614280873) (lf 105564659515436) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509769) (lf 864790090139303988) (lf 123709622509769) (lf 123709622509769)) (node (lf 69827109511283) (lf 91268592222216) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88253503491431971867082756) (lf 1008913530189774888) (lf 16375513196) (lf 88253503491431971867082756)) (node (lf 2089151) (lf 138551887888456) (lf 2089151) (lf 2089151)) (node (lf 193520556802128) (lf 9372062994310682837068) (lf 193520556802128) (lf 193520556802128)) (node (lf 14020088513050675347548) (lf 8781587004781436207116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8560118005452542083208) (lf 1116992774085738550) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 9371810766343270563868) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 137998642282516) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 107762072190996) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 8560027923010472411158) (lf 1204363)) (node (lf 95119232770189) (lf 1135012670153392192) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 8855211866882985787432) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 1130517866820010022) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3195253) (lf 107763280150566) (lf 9597722763)) (node (lf 134702591025301) (lf 1144046257687216240) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 1080958476085788716) (lf 5839151123) (lf 5839151123)) (node (lf 7584161873) (lf 1130538762775740532) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429642887) (lf 15033172035) (lf 8560226107782356140102) (lf 14429642887)) (node (lf 1564851) (lf 131953073193006) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9298059833138968330294) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 891787500258377736) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724199943) (lf 1080958479508570156) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 16643981396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130481580922486792) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 9002749776382260445198) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 118757323014166) (lf 4630814725)) (node (lf 96218744414351) (lf 112163272949836) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 7896107275837910876200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 1130512371275055172) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093893) (lf 3375485) (lf 936856486981271620) (lf 112710479093893)) (node (lf 11437512784544503480342) (lf 109961632350236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761367) (lf 9297978763947629002798) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 7231790284410349322248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663780156267462668) (lf 878300893853155356) (lf 135253218738246) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 105565330604086) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1135012667535818816) (lf 8389369933) (lf 8389369933)) (node (lf 206716307161192) (lf 1044909887589253128) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8486322024707362447522) (lf 1144021519413788718) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 139654620758136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 1130538755527983112) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 9530343438) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 9002758795676143108132) (lf 4764803079)) (node (lf 4362444841) (lf 138546787237955) (lf 4362444841) (lf 4362444841)) (node (lf 61028197523471) (lf 1134999473396285480) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 138001997725766) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11745222791) (lf 10469531676) (lf 127557845844072) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 112161460944936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 9298122879135705120814) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 738665112927502344) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15101075613) (lf 1144000075715338268) (lf 1108013066178445416) (lf 15101075613)) (node (lf 4228309039) (lf 123158187999296) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 9372026963314640552008) (lf 15101321431) (lf 15101321431)) (node (lf 1121531562716496056) (lf 6125057699778824273932) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 92919941079177) (lf 1144013272338382900) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 9150368772665060474908) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 108862657576996) (lf 13356032135)) (node (lf 1482805) (lf 1080981571400237142) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 7379517379178834346028) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 138005085618292) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801187861) (lf 13087801408) (lf 108864805060676) (lf 46732801187861)) (node (lf 1116994424628740264) (lf 11543412780) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123159866687688) (lf 8855355988668131672116) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975260759) (lf 118759604944904) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 117661435084876) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 1117010363385823310) (lf 15101305049) (lf 15101305049)) (node (lf 114852565098911132447113276) (lf 14496661516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3154468875) (lf 1144014371850010678) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035269) (lf 7896125283639350624284) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 16845537300) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244337) (lf 972891878654083092) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 1044953870738718740) (lf 286725)) (node (lf 15772000427) (lf 107215269249088) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 1116978477548552220) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 1130531059885998102) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 4899282953) (lf 3228009) (lf 1098997067341004836) (lf 4899282953)) (node (lf 101716973740197) (lf 1117015860944044099) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078755400) (lf 864785692092792876) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144045712696983726) (lf 138004279427176) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 98966516703378) (lf 639011) (lf 9002947964452679057476) (lf 98966516703378)) (node (lf 499739) (lf 138550008840236) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1144013269854961716) (lf 778333) (lf 778333)) (node (lf 113038991888536552793096246) (lf 12349145096) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229469349) (lf 810742501865848876) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 139651667968076) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1117015860944044116) (lf 876647) (lf 876647)) (node (lf 69826975227999) (lf 6051198666989325418510) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 936849887629803542) (lf 7158066364012550996100)) (node (lf 103365704237196) (lf 918844288233209928) (lf 103365704237196) (lf 103365704237196)) (node (lf 13758980235) (lf 7379508369780556333096) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 1130537658029604902) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3277175) (lf 936839989206581286) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1144050653250650179) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771729391762) (lf 7527082325669036064814) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175186128) (lf 630578721870413832) (lf 16175186128) (lf 16175186128))) (node (node (lf 153933104447496) (lf 16644595832) (lf 114362497499206) (lf 153933104447496)) (node (lf 2056363) (lf 105565196386356) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1116992771199713334) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 972891877848776712) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952352403462) (lf 1135014320024813612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649893058) (lf 136353804124246) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 138001058430984) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 107761669537806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10067214358) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1135019269370642508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 918826688598081576) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 138001863508036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 3539325) (lf 936857586492899398) (lf 918828891447050372)) (node (lf 135802505339063) (lf 123155772080156) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672326) (lf 9371846805035894243374) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 64329148440629) (lf 81372987424776) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 121506572181645) (lf 918841536836894748) (lf 1044949470007853136) (lf 121506572181645)) (node (lf 16980123837) (lf 117659958689846) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 9298276011418640646208) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456473) (lf 9003083039456151584776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2751782949) (lf 900818892459933748) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789314) (lf 9150341751067296202780) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1130517865075179532) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 828752501322055700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 1044936279626416164) (lf 4764917767)) (node (lf 1369155863667130408) (lf 117660831105108) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 100949364644899552838074382) (lf 9372080988917983051816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 61030076637231) (lf 16845946950) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10134659219) (lf 13087637548) (lf 15570763880) (lf 10134659219)) (node (lf 101717107974313) (lf 131952670539816) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 9372080992216517935150) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 7231871349203642138632) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 352291) (lf 900812295390167080) (lf 15973679214) (lf 352291)) (node (lf 1581247) (lf 112163608428616) (lf 1581247) (lf 1581247)) (node (lf 2089183) (lf 1080976068271833164) (lf 2089183) (lf 2089183)) (node (lf 1007723) (lf 9076536751577721241612) (lf 1007723) (lf 1007723))) (node (node (lf 101716168319113) (lf 878307492667850806) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 7527091322972686172188) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1130494775867523092) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 1044936278552674324) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 127553281785876) (lf 1204357)) (node (lf 1417261) (lf 963875884313002048) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1134992876326518812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 16845553686) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 109960357789828) (lf 3457387) (lf 9076843009546522525732) (lf 109960357789828)) (node (lf 134702322573477) (lf 1135030264486920288) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353737) (lf 918828887621337132) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 16846225512) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 1335380) (lf 1071975471724216388) (lf 1237015)) (node (lf 1007679) (lf 105564793733166) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 1144013269855010868) (lf 1007711) (lf 1007711)) (node (lf 140204444672231) (lf 8560172030501967134728) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 16107044942) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1144050653250650196) (lf 1925349) (lf 1925349)) (node (lf 14093884496544365527102) (lf 6125057700878335901710) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 107762206408726) (lf 2483101701)) (node (lf 3154468903) (lf 1117002669690388552) (lf 3154468903) (lf 3154468903)) (node (lf 59928551710789) (lf 819747496795750440) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 16846094520) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42334217805837) (lf 3408249) (lf 118758396756006) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 1144052856904466556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045637) (lf 7084369475098456277038) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 972855593964519432) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 17046986878) (lf 14497136710) (lf 237595)) (node (lf 4362575917) (lf 12080283700) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 8855355995265201438784) (lf 6510321749) (lf 6510321749)) (node (lf 9150697582724241866934) (lf 9002947931467330224136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100616656707719) (lf 878300895061114926) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 136354475212896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1130512367248523272) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 9076734911060837531662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 828753601907441700) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 5637783619) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990906280989769868) (lf 9371864816135868874792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 13153894427) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3441023) (lf 13289062470) (lf 1171471)) (node (lf 100617327796375) (lf 139648446742556) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 9150503890549486485550) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 82472499068936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1826967) (lf 107212853379100) (lf 13959528528) (lf 1826967)) (node (lf 12684992669) (lf 138550679928886) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1080973869248528456) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 6051171644292049518604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046766631) (lf 963869287243235380) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 7527046286976412385308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099005867796758692) (lf 1130538755796418572) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408153) (lf 738671709997269012) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 972885282657959972) (lf 11208302727)) (node (lf 12282405043) (lf 136350381572180) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 9297942734051098345516) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 1130534362313244752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 945853788350218387) (lf 13087703092) (lf 16376070260) (lf 945853788350218387)) (node (lf 136901614297257) (lf 95669054717996) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076770979996205891734) (lf 7379562419573154644020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 8560036922513145774088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1400995) (lf 918841537642201128) (lf 130857453863016) (lf 1400995)) (node (lf 17114325175) (lf 123158724870216) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818524) (lf 9371909871923351961676) (lf 193520556818524) (lf 193520556818524)) (node (lf 2056427) (lf 891789699281633292) (lf 2056427) (lf 2056427))) (node (node (lf 828755251310133384) (lf 963870386754863158) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013063) (lf 7527136358968959959068) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911047) (lf 118757188919316) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 134150351650836) (lf 1204359)) (node (lf 7315365933) (lf 1080971125838446656) (lf 7315365933) (lf 7315365933)) (node (lf 8560262142083443769480) (lf 6715389554328785485864) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 138001058676774) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 109962438189188) (lf 3162479) (lf 1044936279760633894) (lf 109962438189188)) (node (lf 134702859493557) (lf 1117024662070427760) (lf 134702859493557) (lf 134702859493557)) (node (lf 131956429430984) (lf 1116987273641574444) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 1130537662861443182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 14362001475) (lf 130855037943876) (lf 14429642899)) (node (lf 1548467) (lf 11677630510) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 9372080995515052818484) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 7674737322161552801800) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113556504708) (lf 94568939421740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 14362001492) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 137997836312584) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678910) (lf 972867688995258382) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 9002947939163911618582) (lf 4630618117)) (node (lf 7449468943) (lf 1144024269602144328) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 7527172394363048755240) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579047833768) (lf 138005219573878) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112710479093899) (lf 3539321) (lf 130853024677926) (lf 112710479093899)) (node (lf 11437512784544503578662) (lf 98966515908636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879316) (lf 819750795330633774) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164980977407000588) (lf 878296495806578716) (lf 13288439878) (lf 10478164980977407000588)) (node (lf 4094074909) (lf 136351522422836) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1135012667535769664) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393833) (lf 118756383490056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005338427527) (lf 1080959575597277230) (lf 127005338427527) (lf 127005338427527)) (node (lf 47833655336967) (lf 138554572243056) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 137997836976136) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1071975468100337678) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 4362461225) (lf 131954482479182) (lf 4362461225) (lf 4362461225)) (node (lf 61028331806791) (lf 1144006672785195048) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630630988) (lf 118760543928347) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961593105863866925062) (lf 131954482479139) (lf 1071971072872398928) (lf 9961593105863866925062)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 1135002771931119662) (lf 122610110881943) (lf 122610110881943)) (node (lf 112434528969722038816768052) (lf 7305649318299359805448) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1581213) (lf 1116999920441557020) (lf 135253889826896) (lf 1581213)) (node (lf 4362592311) (lf 12885540928) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 8855401035659521736776) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 81373255860236) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112224777) (lf 1116999922052169780) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 783712102304301084) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 972868788909555732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8560181053094384680996) (lf 13355835527)) (node (lf 16308953267) (lf 139648916504660) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 810742496161595436) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 138004280311912) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3557007381) (lf 12885426211) (lf 8560181070686570725444) (lf 3557007381)) (node (lf 136902151184553) (lf 109962706092076) (lf 136902151184553) (lf 136902151184553)) (node (lf 136904298930391) (lf 9150449850652492824628) (lf 136904298930391) (lf 136904298930391)) (node (lf 69827109511255) (lf 882806691161735176) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88255274414894044227608610) (lf 1080956277062172707) (lf 16509747308) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 9372081008709192351820) (lf 123710025179345) (lf 123710025179345)) (node (lf 14020088513050675347516) (lf 9076734909961325903884) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1044936279962468488) (lf 1116999922186387510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125705) (lf 9298059818845317169180) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 1130534358286712852) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 7674737328758622568468) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 9076536757075279380502) (lf 1335435)) (node (lf 103915460010125) (lf 1135012667535679552) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 9150359772062875484200) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388457) (lf 138003206160422) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3228021) (lf 7674737338654227218470) (lf 13624254603)) (node (lf 103915996881045) (lf 1144046259834699888) (lf 103915996881045) (lf 103915996881045)) (node (lf 102158438002440724053245970) (lf 1135001672419541036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 16846323828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905047) (lf 15033983072) (lf 936857581392625734) (lf 14429905047)) (node (lf 1564843) (lf 136351119769646) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 9150503894947532996662) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 8781541966586139164680) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 56628540203047) (lf 1080971124496269356) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 16912449620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1130484879457419272) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 9076536752677232869390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 14496743446) (lf 9463472261)) (node (lf 131403384971431) (lf 1008918477656555596) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 8855337967672552390696) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1130517868833275972) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3391869) (lf 118760410644548) (lf 112711552835717)) (node (lf 101717107957927) (lf 112160655638556) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 9371765740242601426990) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 7305577260705321746440) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 819744752848519196) (lf 1044953874765250640) (lf 10537312397)) (node (lf 8389107741) (lf 109963377180726) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1144019866924777536) (lf 6241755165) (lf 6241755165)) (node (lf 206716307144808) (lf 9076842994153359736840) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8486285992611741450374) (lf 819754099167117364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 139654889193596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 16845438984) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 130851414065166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 91270471270436) (lf 1543626759)) (node (lf 7583670313) (lf 138551552344142) (lf 7583670313) (lf 7583670313)) (node (lf 100949364644900102929465414) (lf 1144006672785244200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 1130534361642156102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95667109314694) (lf 13087506460) (lf 130856380727406) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 11274928168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 9150666020136072118318) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 8781388844198808289288) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15033958556) (lf 1144021518205829148) (lf 15571026024) (lf 15033958556)) (node (lf 8523341879) (lf 131954281152576) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 9372062992111659581512) (lf 17114603743) (lf 17114603743)) (node (lf 1121530463204868280) (lf 828752500785184780) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 128104447402149) (lf 1144013269854871604) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 9297942725255005323292) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 137998239629326) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 882806691967041556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 114360215797796) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 1117010366271782998) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632502292552) (lf 819749695416352812) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9372026984762366017710) (lf 138005219836022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 13423108168) (lf 972891881875308612) (lf 99516339626131)) (node (lf 1116998273120780456) (lf 117659287601196) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136354476007638) (lf 9150503893848021368884) (lf 136354476007638) (lf 136354476007638)) (node (lf 69826975260727) (lf 1044936277747367944) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413531813) (lf 1134999476013858856) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 123158993305676) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305041) (lf 1135024762163740750) (lf 15101305041) (lf 15101305041)) (node (lf 139105000128732) (lf 1044912086612508684) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 7181033515) (lf 1144014369366499382) (lf 7181033515) (lf 7181033515)) (node (lf 114912455598217) (lf 9150503880653881835548) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 1130494776001740822) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 936830093601931284) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 118757188796436) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 105564055699520) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013001) (lf 1134992876326469660) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751456828358694338600) (lf 137998776500246) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1108004266595762212) (lf 9740205152082650513412)) (node (lf 101716973740181) (lf 1117015865977405536) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 9298023798844391161900) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 1130534363923857512) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 1335374) (lf 114362363281476) (lf 98966046916740)) (node (lf 1007677) (lf 139649520484396) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1008905279020630068) (lf 761939) (lf 761939)) (node (lf 140204444672243) (lf 7305793433487435923464) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905424130181) (lf 878300894926897196) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 688206) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1135030259721961556) (lf 942187) (lf 942187)) (node (lf 14093884496544902529118) (lf 81373390077966) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1107986673470193686) (lf 1089541)) (node (lf 846771849111306380) (lf 109964249645128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 810740297540993064) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803241) (lf 1130538757541249062) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 24740957888523) (lf 3309943) (lf 9076734924254977064998) (lf 24740957888523)) (node (lf 9002857885867424759956) (lf 1144050657881211000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 810743596075876398) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507124957392) (lf 9076428662987640897544) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 18790662164) (lf 16912769148) (lf 1044953874094161990) (lf 18790662164)) (node (lf 1126004373065187498) (lf 109963242962996) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 9298059838636526469184) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 8560226073697495678984) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100617059377319) (lf 1144008874291871788) (lf 100617059377319) (lf 100617059377319)) (node (lf 918844288368394372) (lf 138552827412566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1597603) (lf 882780298318929928) (lf 1597603) (lf 1597603)) (node (lf 3416479) (lf 972886380693209102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 130851950936086) (lf 11074117765)) (node (lf 1071952929991475342) (lf 1144026466477916236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990906280989769924) (lf 8855355982071061905448) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792478765) (lf 1130534361507938372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707914) (lf 3359103) (lf 118760544862278) (lf 918828892453707914)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 918829986730311726) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867109) (lf 6124994647185017716744) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 990895282651824268) (lf 85767142006812) (lf 9076843033735778336848) (lf 990895282651824268)) (node (lf 12685058221) (lf 123157516910646) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 9372081002112122585152) (lf 16980353229) (lf 16980353229)) (node (lf 136905775456441) (lf 130851011411976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 22542605918217) (lf 918841538447507508) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9371702679952213475356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 138003205947404) (lf 16443547845) (lf 16443547845)) (node (lf 3326223) (lf 7231862348601457147924) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 101166076493860) (lf 4765048839)) (node (lf 1466419) (lf 123156241842260) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 6715398563727063498796) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 138003206504528) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 11678277678) (lf 1507436) (lf 12013707411)) (node (lf 136901614297269) (lf 136350717116456) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061571270) (lf 7527091336166825705524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513076) (lf 7305658325498614562824) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 417827) (lf 900827139132686376) (lf 16376332404) (lf 417827)) (node (lf 17114341567) (lf 13422411848) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1135019264605585484) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 90169349013516) (lf 2072827) (lf 2072827))) (node (node (lf 128105521160357) (lf 900827140072210486) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 819740899323330588) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 1130511268542185492) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 1071957876316946452) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1098959680724369428) (lf 1335429)) (node (lf 3020251173) (lf 963877535526600768) (lf 3020251173) (lf 3020251173)) (node (lf 7969930299079227113608) (lf 1144000075715477532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 1130494776941264932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812293645844612) (lf 3195245) (lf 127554355527716) (lf 900812293645844612)) (node (lf 134702322573461) (lf 1144037459110920259) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 9298077842039919706156) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856913489) (lf 138004682096748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691175955) (lf 688195) (lf 14497120324) (lf 3691175955)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 778267) (lf 9150593965840568942644) (lf 778267) (lf 778267)) (node (lf 140204444672215) (lf 882780301003620360) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 16643981390) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1144052852273938516) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 828752500919402510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 108861718052886) (lf 4630585349)) (node (lf 4228243495) (lf 1117002671837872200) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 8855256902879259574312) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 138004280049768) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797112474035109892) (lf 3424633) (lf 14496874534) (lf 9887797112474035109892)) (node (lf 1499191) (lf 92369446043676) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7379517380278345973806) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 639585921125171208) (lf 16577896691) (lf 16577896691))) (node (node (lf 221203) (lf 17046683715) (lf 1044943972449714246) (lf 221203)) (node (lf 4362575901) (lf 117659824472116) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 9298077853035035983936) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957162926262) (lf 9076734907762302648328) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005875314855) (lf 864786796906020910) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 118756382826504) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 114358739402766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 7231871364596804927524) (lf 13221798021)) (node (lf 3154485289) (lf 13086916686) (lf 3154485289) (lf 3154485289)) (node (lf 990904631520952460) (lf 92364614516776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429645) (lf 13154345028) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43433863536647) (lf 3473791) (lf 118761215950928) (lf 43433863536647)) (node (lf 135801968418983) (lf 94569274638376) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 9298077843139431333934) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 6125057697579801018376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1564815) (lf 963877533110681628) (lf 9076870055333542608976) (lf 1564815)) (node (lf 16980091053) (lf 139650191573046) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 1144024264971239496) (lf 6510338135) (lf 6510338135)) (node (lf 136905641107641) (lf 6051198665889813790732) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57727112241161) (lf 1008905283517022260) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 9371720694350722990108) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 9002749779680795328532) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 8560172045895129923620) (lf 13355786375)) (node (lf 12148170899) (lf 136352529055828) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 9371729710346070769708) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090799) (lf 1130537660848177232) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 12214255651) (lf 16510287990) (lf 1220629)) (node (lf 106115288703145) (lf 98967589650476) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 7527136372163099492404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982748852) (lf 747672312182259720) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1466531) (lf 107213658685480) (lf 134155988795496) (lf 1466531)) (node (lf 1564847) (lf 131954818023496) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348688) (lf 9298239989218691383372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 8560226075896518934540) (lf 2072701) (lf 2072701))) (node (node (lf 1044936279962468516) (lf 1080963977066709046) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 864776895999770652) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 138003206012948) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 7231862349700968775702) (lf 1335431)) (node (lf 7315234829) (lf 1116998268757762112) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443753096) (lf 7084324435803647606824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 1130511269750145062) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 3285391) (lf 7674728331454972461094) (lf 1006739467)) (node (lf 101716973625493) (lf 1135039058432458864) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1135001672419491884) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1130538762373087342) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782145171) (lf 14362894422) (lf 134153572876356) (lf 118209782145171)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 9150449851752004452406) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 972886380290555912) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368103) (lf 107213927120940) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 15033172052) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 2056219) (lf 1990887) (lf 1990887)) (node (lf 1148555360443547838) (lf 8560027918612425900046) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 114359276273686) (lf 2483200005)) (node (lf 61026049777679) (lf 112163272900684) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 900812289685913640) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 2056376) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112711552835723) (lf 3187075) (lf 134151559610406) (lf 112711552835723)) (node (lf 11437512784544503578646) (lf 100066027552796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 7896026214343152943150) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880243) (lf 6124985639985762959368) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 878297595318222876) (lf 130855172161606) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 138550545711156) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1144019866924728384) (lf 8389369941) (lf 8389369941)) (node (lf 206716307161204) (lf 1071975467697684488) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 127005875298439) (lf 1116999921649516590) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 139654083887216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1130534357481406472) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 14496677902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 747687705345048612) (lf 1543577607)) (node (lf 7583686697) (lf 136347495546947) (lf 7583686697) (lf 7583686697)) (node (lf 44535523106831) (lf 1080956277062533160) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 138003206422598) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1216014783430647814) (lf 136350381572163) (lf 1107999869891428432) (lf 1216014783430647814)) (node (lf 7010591510958326464662) (lf 105564391079976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1144009971320078382) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028083) (lf 972867688592605192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1843357) (lf 1134996726765027356) (lf 127557845221480) (lf 1843357)) (node (lf 4362592303) (lf 12885590080) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 8855446071655795523656) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521802424) (lf 6051207673089068548108) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7046766601) (lf 1135006073083625524) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 783712102706954268) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1130517865209397262) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 9002758786880050085908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 891802893421166628) (lf 11208417415)) (node (lf 16308920467) (lf 139651063988308) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 9297969755648862617644) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 16846094444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5704491029) (lf 12886237248) (lf 9002902928456405270596) (lf 5704491029)) (node (lf 864792845495992488) (lf 112161729380396) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 136903762043081) (lf 9298023803242437673012) (lf 136903762043081) (lf 136903762043081)) (node (lf 69827109511223) (lf 891813890416492552) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274378863047984037892) (lf 1080971124227833896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 13690847308) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321433) (lf 136347495596110) (lf 15101321433) (lf 15101321433)) (node (lf 14020088513050675216444) (lf 114358605185036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1044936279962452104) (lf 1135007172595253302) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 918820091125661724) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 9932333076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178801) (lf 972886381095862292) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 90170020102166) (lf 1597579)) (node (lf 846771849111306380) (lf 1135014321366990912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996939) (lf 9371720700947792756776) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 1130531060959739942) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3277173) (lf 9076689888258703278118) (lf 11476787339)) (node (lf 134702859460773) (lf 1135043456478969976) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 1144008871808499756) (lf 16309215443) (lf 16309215443)) (node (lf 132507124957392) (lf 16846340214) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 963870385950048390) (lf 16107462768) (lf 8781587036667273412678) (lf 963870385950048390)) (node (lf 2056383) (lf 138550143057966) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 9298077847537477845046) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 9002902895471056437256) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88858040197222780681601030) (lf 1116987276527599660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 17046683732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1130485978969063432) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1044917584170647574) (lf 10000343173)) (node (lf 131403384971407) (lf 1008918479804039244) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 9150485872852442087464) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 118760409694235) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 3416479) (lf 1044942878038360132) (lf 112711552966797)) (node (lf 135802102669491) (lf 10469621788) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 7527136368864564609070) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 7674512142180183867400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14832345237) (lf 878301993364799516) (lf 118761215328336) (lf 14832345237)) (node (lf 12953559221) (lf 112162400469046) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 9150548936441364922432) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 127552476479496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322021408760414342) (lf 864790095440904244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 6641584557038233780252) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 1130494775330652172) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 135249460641806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 882806693040783396) (lf 2617368583)) (node (lf 7583834157) (lf 139646433083459) (lf 7583834157) (lf 7583834157)) (node (lf 100949364581849158054887438) (lf 9298239969427482083368) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856700463) (lf 1130537660177088582) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1543675923) (lf 11275624488) (lf 1769656) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 11274977320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9298239972726016966702) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 9002749773083725561864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1335331) (lf 774711505823563816) (lf 130856380121196) (lf 1335331)) (node (lf 8523341871) (lf 136352327729216) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 9372081006510169096264) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 7231862344203410636812) (lf 2056315) (lf 2056315))) (node (node (lf 101716168335497) (lf 1144021519816441908) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 7527082315773431414812) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1130534357884059662) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 891813891221798932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1044953871812460580) (lf 1122313)) (node (lf 11363464594523139899412) (lf 1117010368419266646) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12396716465226540220488) (lf 7896026213243641315372) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 1769499) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 13423370312) (lf 8560226106682844512324) (lf 99516339626117)) (node (lf 1116998273120764072) (lf 123156845821996) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 136354006221000) (lf 9298077846437966217268) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826975162455) (lf 101164197445640) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 95119098552453) (lf 1135014319756378152) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 131955086458956) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 1135043453861691470) (lf 15101272273) (lf 15101272273)) (node (lf 139105000128700) (lf 127552744914956) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 90068884478223274941366282) (lf 1144021519950659638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 9298077833243826683932) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 1130511268676403222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391797) (lf 9002947938064399990804) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p33954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ac06e52e3827a011406142d38e0e16a2167c2cf05a60c9a454c815115121de45c88770b1106fe0b581be914322dc45052e18bce0fa496fc5c30c654b7616481bea5b70e04017839ca5b312ec157811ea5a30e24968526b84120c9a412d26b10494b5e0b185df0562068a968c04d25a14b560b185e10345487e2f4921ea5a722fc435856aa5a30ffc1d5488991121fc28c1c0090032460a967c13d259b0024965c01502054b268f0882ea58f219c3f744d58a3e111a268c4d509a214a2962d24f11014b0e11981a0a4af2e3c5d9865b177513be1c583eb24ad13b6276851d09dd47f603d91fca5831abc2e385a8a57f171c92c52bd8712460a95dc2b12551222640a88890c054ae62ee84c307711ee643387b8a56f01ac04842df8be201bc1e542dd85ba0c6c16f52b58b821d2c31952b38b821d3431952a982c64aa2958c7970d094abe06892ad8fd61f1645187c4a55713641e552a98bae018c0d152a78d5e1d0c39643c587160f12952c1eb2547102c04942ad80ea0f22154c2ad062a0aa28efc07b23bd31de26b83c498e331dc67b833b18e131de198832b065a31da950c169008e0632377c0e502011ba6377858f0dd14a7e243854108a14a7636586cd1a754a6e2ea8606a533172c0ca529781360302162c5c70dcd0afe16282bf064d4a561b482d68e5f2054444417782c200cc10c81768e571cac2cb872e838317cc0e0529386c647ca948c0dd0406026c113528f871215041d6481386222084409528d856e2334404c8b110114a2e11082290406030a944c7290e4e0b5427452878136030a44dc8b911354a160b682030049231e02d88c6a50708ac33f5281802e16a293fc5e1076f0e0c1db526d805a49b293ec38300ce0ee293dc05900ce3c7a44fc897113d49e61368326a4ef05ac2f785a8a4eb1a0c3d9527381d61344252527183be17bc03681bca4df49bc59b86c9165949be36586cd173949b60b083d9038e01640bb87df810e1f7c935c8b90f6949a644287fb91461fea933c605034249963418880908f219c4235263916e1fda930d24f1081231e1c183b7010e20b445b87b2909b231c464884ca4bf0804121525d88e62b7292dc4b1118221464588850a4b30e24200925780860eaa92ac5a90ed61ad4294525387fe18b28ebc5e30c5d22f60b091d702f51e9e45e87a724a321ac2b648af91821cdc3d4c7a9115d0e6e1c0839aa49f22dc416524d82c205da3bac7610ee9492e035808ca493178c31652418ed64902923c3810b620f741cd52458f7a1f82921c67f04020c9a920c6b10a5148fe0728102819715941b98798818f031c00580caa47b1da42b087230f2d48ee312923989121aa291bc3670ed21c1c3cb52358ec61bd43c352338676194c3bc523190de21c440e522f8a5a15a2916c76906ce1e623c0c5470f01042e32d9150820b0414006810a812b05a402085c9053207940c94093812a002404947a1809a0e9a3cfc0070f421e7a915c63d08510f3603c83cca4531da438387970a3a1aea913c56f0f1a48968be88688f9f22c43e743cd871613942f883cca4470dc43cd52218b860e9290fc16b058e07840df521d84ea0c9a90dc26d05b148660268106a42f22dc440521581ca047a3cdc7690f350f1e1c583c6a4270e240b4804f0049225645b8894a423137c294520fa416220a906c5cb009e0ea2414c8671051482e45c87de878f13641f683c6a4130fbc903c5e72401481607383268fcb012c15081068f4b1e943f2520387160f1a900c38b079147f61c591fc851b0a342e486b30dd946060bf80248ee71d843b9483fa30220fa8ffc769038217bc2f9879aa3fb17d41e451fb8be606fa8fcc16b038147de098815ca3eb1adc39651f3840209228f8c38b079947be8ec856ea3db0e2c2fa83cca3d705ac2fa81c0a3d31504243844891230d041be47bd91461ef241ec8c91079200e45188908f5f1ebc40151e78a8647961a591e38ece1e028f0c8b91049477e2fa81bea3bb21a442ac8c910a9476e3e9886a8f571eac41f51d9a2fe21aa42cc87110b1215e3d48856a3af20a443387e2a3ab0d048d851d3900222c43ea47958ed21e528e8c8251172220a8e7c259161d473636583370eed472e40088b1118147262f5867aa38f080412251c58bca18b231bc58b0e5118d631a858b0c6d470e2cb859d0cf547062c5858d0cf546fe3d688c2a37b02948d851bb8bd61ca28cbc339232d46e68be88baa36f1d8c2ac865b0f0d46a619a91a8a36b0c0c15b51b382da05bc19351b1840208928c6d18d16dd46be2128528a35b0c5c12251ab8ece0d3c3c151858ec246123d8c7b1100a0ada8d4c7610a7e1b2c3bb51a786aa461a8d2d18b06ed468e40c87d3917e1f4a8d0c17d068e087a3ffc8bf0ffd467e1c6838f0a51467621f8528a337126425a5199893213228cbc53f0c961de28cac26d23252fd6198832f17e9464e1008347064d4646096853f026d463e0778126a31b097c57a518ba2fe20628c4c7b110aa1322657c35706aa32ba8c3c269056d461629f8776a307171c1d548758fba1a0e45b87e68d031a042ca8682903f1ebc40f479d8f3a21d42c451819132233a3fac8990fe945fe45f88bca2fb2324463517b868e08823ecc8c71192205a3d6c7ad0fb145e623985510add45de0968533065e04da2b9c423088d15c62b985050ae1) (ReplayFast.packedGroup 6 0x23290bc26f01d9419613980eca03341940e6904ca02f00d42ea92671eaf4b241dc460b9eae406c80c90170baa115c0308035242e499a304c845104d160e30585830c114d864408600a6bf01bc90148a380de228a9aec56502a54d6e21280a2845308a404953538f861f148f0883125130e6c2c183b6845301ac925800d023e0abc11488a3007a41f40e181e303d64d4c94484571f1d4d660ab8abaa5133e4c7b0928920a14d4e5b3806b0452228c925804320fa41ec1e89070a513025c02f823125113f267c983d11f2108a67e4809281a708a4069506f8462035a7e4d24b007a010c013806b20fa070c83793531f923e5c7c98f4d1f22175493391e111061a6c9a04fc9a6a641f4035924b008600f4006811f20de00fc7e4935788ae2d9a9aacf5b0866413a7e4c02720ea3d848358fc9012e10cc93388270f7a02bc07a8b2705ca41829a9c06b240541be901906f20ea0f748355351a68216c401c888323c20e729a7c5d5076d4d3602f82310bae06829a5c5e125594d0e4238886a68316c430253398bda0f2a990cf9707ae3e4a988cf9707ba3e42960c5d50d360edc241d26109054ab602f823103424ab406b52b9a58e4b52944c0d1255a067a933c433248d41be1eb83d120dd49269a18f952492414a929c0612493178411888c9919249fa91ad3490bc208c44645233a3861c9a8ffd1c12491473606a92ad0341465e83983d720fd232641a87e7034122fe2f781bc91631a6c83a48a58bea0f2a451c5e707952266299856c912f467c990488d8be64a22445c045267121fe2eb926690fb05ac8ff487b87124d0243cc68d262121c61c492c090df0e0c95c48678ec248ca432c5572469218e2e19252826f04b409b477b8ec21dea0bac16102e905ee0b0817a82e705840b9417982c205e209cc12d027104ee096813a826704b40994135825a04d21ccc38107310e7e1c0839e834b058c0d2419f82c6067a1dcc383077106860b181a08f131d8c3c4478f8ec61e3a3c5c7630f151e1e3b1878690c31d848cb48218ec247323bbc7610eed0eee1c183ba8ef31d843bc478d8ec61e32071c82101c5202e410880a8fb720843ed481590e221ba3e3c8150f8d1eee40a87ba800f219c003483390ce20ca3dfc8670f7d18ee44c863a9077226441d48019162200242ec8bf10b91f2645f87c88f4722fc3d14839917e20e23f9c8c90fe520164648804893b225c24e426b912e09aa42fc897114910864518420908b228c422463b911a18ea42ec88b0c75162643f8588909721f42c4483790f61622408c8790b11144e4328512901f218428947fd90c6144a3f9c85d0a251f2642f8512893b212c24e4421906e1082188c81106211e8e407831084d71ff413541ff8fe607fa071c7c901c5001e3d18006a69317840338457076d4d1e2f683c488b7018422d534580d64bca96ac06725a90b7e1c582de855b0e2c156529982d24a62938c16b24e105de2dc8176a4e70e3c939527f80ce49fa915c38d24551e063b387808f430e243d043c780f20f1a910c38924411aee3b586ba841705b410547938ed21e4a3cbc7690f2d1e663b48798837b05ac0de41bb82d606ea214c38d085106560b48194832705a40c9418f82d2063a0c8c169032106e60b581b8874f0e241d343ad87120eb2320c76d0c811dfe3b3877e8efb1d9c3be43cb87160f2a13cc16f04f112961c784a4831b05a40c647838ece1e0a8c2c33d23090ea61c483a8874b0e241d242d580ee0b52272c5f109c9487e03b921ea47b0db491e40cb8ed2032a8f5c07b23d548361c4920ca357151c8d5534380c2019c7c6534188860ea299fc321063a0b62114c7c11045088e111831704514cf602183eb01214cee0379200a67304f4080801b0181499e0e69266a66f01bc96cc5ed2401485e96483b6834717540d1921725354656035808a905b0da48ca47f180da077c96e47e7902a1fc20d1c16307061f9c41681a325b20ee299ac2bd064d4cce034808ca663022c997c00b01b9499e0b182330d22499a996d2650c094cae0218401256d488e08f800d011547ee2b0922285ab05ac16a91faa58b4b14302532985921d2417e532782d60b242f981baa64b027c06e52dd82d64b7263bc5f118ed4c8e435884f917e213a990d2410a5203ac252531f869205721cec38107394c763a784fea637058c0d141c180ee05ac16a81c0a3bf05ac8ef52c382c64b0a8efc2c723bd4c6603a91f0a62f16c42e886910c094b4e969884ea5bb17cc96e531580f647b2397c7bb0e5e1812989c72f0f754ba627192e8a5571fc42c4881510fd489e03c92aa89cb0e2c03c84e5079522e62a99226911f22e444748b78086078c04847c1916e1f02988c2170b6e10dc9765263a4c6098a978c16325e14c3e01f8090a5a3170c968480d91922034188530d868e0aaa985c6af0e4d4c260e1809288b7176422d83b6a60f167433f5305807e02321e4c38b0bce0fdc1e4530382d6477a454c70511521fc2980c71709d94bfe0f5809287570e241d552fd807e022a97dc3b725f303543e28830a5ef163433f52f58a46147c27352f3807a022a978c1a104ca498e93187e6a5df17043194293807a0232143c293050e0c9a976c6390cad4aae2f3838b25554bae2bd8502a5570fcc95552c7a58e20ca222c445088214a2974c4dd0a514b9e26d811ea5cb)) (q (ReplayFast.packedGroup 6 0x4f26465917f104120fe3c6883f08c14f1e15593c5864208829e1c5370d921dda9e0c6c923094efe3d488cca77b214425853bb8e021e2a15bc111056d4ee61ae93b78dee1e2a09dc3330a6a02b407d813aa76b47042f18630a76717a40dd483b8f522302091c7cd02451f5e41d87d6a763216446853af8be24cea0c7c5c9031d4eb646087a90e794eae21485288f9b1f4c3e653a9809606329d3c1a7048540862e2818e9d9301e49014ec7a0423b2403380651d8d3b268108ee700c63b22810c05700b2016c81053a58b7e49220a2c5c500820642084c0450212051429453a38bc206829d0c0e704f1182e039860aa73f0dcc3cb539d8aba1e5a9cdc07525b14e6634e8630916f12bc45b53978b960fe443d422980e608a29cac27b02f14c1e2cb9306a727011c0c853918b8a475a9b7c5cb26dd4e3e3dc8086a6ab012c9aa538d864e4e2e3598278a713172c027901aa70f01dc16381bea70b1ee49b95383809617241508192a7030f9c1d5537f8b6649229bec5cb009e0eb2915c09d24554dee2ea83db005a16cc397537984160c9a9bbc63f04154dd62ce858d0dd541ce2d985d10d2241cc924537380520154043537181ca0a5c08351df83b2477a9b7c04f07551cbe3978086a6db134c2668528a6d710f429452698ba21a3c22a9268a6d315fc27d43fb8b860fec43d5367809a4af243dc04910f54d5e2de9248a587176c961535583ce17149a9c29703254d2603c9206a67316fc1cd52c98bce4b22972c5db00524b92990c4230c814c4613682daa5f301c43e252f18afe1252972c23724eb021c93a81a0a5930fbc15652c58bce1d441f98632a58317d40de52ad8d360f5c302528980be21d43e35271897615fc2805269a58a0eda933c39b23a21812424c05f1091492601982112499212604b8848a46b17240c9523380760f4c0bc920f253547b613192690b05473628a84eaa11b162c900508780820242842c58b0321420e1a391b0a0eb17140c85073a416220c302506f88ae4b02836c0670bc24b0a835c05f0462175c978504f8082023280dc1bf037a064c41681909f33172c0c94f85880e024a7b2c5cb03210f2603783c89ebf01040454d518036041a45fc5d71f0911462eb81cf0341112e225851908a11fc62f080670466115446447c58bc2019c34192e50341182e12082df8bde47e2114c241117d037e1b582da81af128c35b80ec81a73e7c16f80d303c601b497985e9037a08ac114840308160f3c83e80d708ae01848368f63012e10cc01a8f9881af3d7c069c2df00da08a41e7907d1aa2115c030906903be1fc4069908d0bba0edc41887c501ae406c2618b8881a708a41e7907d1aa2115c03085d5076e20c416f9069105e1f1403681df01ae413c20083af25e6182c3f892fd1712241426180df01a63d92827d07d08ae01841e785d5076e20c43e2806d03be4bcc7b18097209e0354841822b24e1418e1b0837ca0c315b43e4886aa0a311fc421884123c2493c944504f80c2116c11a92f89f1b09b41514f898be606f26a8c2291aa20b7c7c481df00da08a47c6808a9f133e248304fc7841216a27c6c04323da103206bc2c701ae06e27c4c2df00da47b216fc2df1f3d3d6e2f5923285bf417411483cf05be41f49a488310f8a018422b906e85bf3e2411483cf20fa3e3482883f700de0fac16f905525e6413c34d93551eb611fc30488a29f1b41f41148f8920f6017c1fa83f700de4bcc7b1907f1f1a025c2eb81cd10913e6e8e091d69ebf08a41fb907a81bf478403083831f8e3d7c06f80971f361e7a7c6d07300de3e3282cc06f0115405e21892469f93157c2c04f9d86da0c9a7cdc8a300623f1a7cbd1c30e613e562a1877c9f2716b434a86009f231f643c64f8f8bda47c27c6c45923e217b484140d78456035a069c09701a6228a7c4c229079e070c7c483f720ba3e7c83e8f8d20f53e267c4908e9f1b017c91a4f899f3e41f41148f8903860f3c7c690510d36115c03085d5076e493c4409341209e10049244f8da0fa175c0e191cc9f13070c1e783f507d6414c7ca85d720da3e162d8869b0c0a2204341934c9e9b04f40824d5187ea41ea444c541088d0b7e22c91f10bda4162114d07d04520b7c444806d114a3e347c48f9300ca3f240488027008600f401f8f911e9a3e1421990171f2e17a46a892b51f1e3e6c3f885bb095e3e741cf92c910dd405e032901709863e7496e8f8e9f93077c7c74d518bd2078c83690630fe24acc7e59087210a130c2578d509f334d4c06a4f8da0fa0b7c444806d114a4d5c83d48a3806a499a444cf9f11120b7c83e88a3012522de2dd839c91631f0406848a38386228c22b925320b9228e451907a91133e7c049935f05be41f40e18b6708ae41d482888b10bae4d3434188812682181483585af20f24afc83947c78462068216fd07d255a0b7c7c6806d114a3f2445b932085bf024c11492ad1f1241f43e382df03d63e3a16fd3211f2e4c4403782df2672175c02192bf1f3a3e640488f9b05621cd434781c30b5e222495452ada55a4d9c0f18092a6cf4ab403688a520fa41ec1eb908ea55b4ab4049536586260b82240c48101a94d2e02185c307514ab682e907d26be070c83d8457269641ea8e6d2ad08ae41ea8cbc26d0549212611891cc8f8f41f4831935f25fe465a240c4810f8e21229b1c04300de) (ReplayFast.packedGroup 6 0x54d61aa91a5298154ce03992dcaa6301cc0df552f84e20c9aa96c58f0b161cb2a95d4eb055554a619391b3040a16a2a93c18b044554960458410aa47465415d55218036047aa8fc87502f1547635a85a8aa37105c206806f23e1546603681b8aa2f01a415d5515817e0572a89c09f041554469cf949b0195543e1a382212a1b0a14193550b8aca1e4a44fc6d5113e20daa84c6790b51541e1428226aa0b1c6c2d45321840a4c82a81c3552349540640f8376a9ff0d34a7ec0bf044953ee05f91b0a9f31c449cf54f78cb2032aa7ac36b064d530e1a3817d29860aaaa79c523088d505e3249416a9e306140fb54ef840e4e9aa76c5a90e1606cc16c54eb8642089aa74c28b044d1c5636188768e171c2c38a85a881bf09b406f54e782fa07daa72c3470316538e1008220a9c319bc33985a891731d8c45c51ad86c646b2a57c3d7295d523e2eb948ea8bf0cc4a2f54df8a5a12d2934c3d724d148ce2df9232a0d7073483552ad8baa4ab245fc3dd117d4b9602f92e4a887171ca2153f586be4fd2a59c54f233152c62d794b2a8df16f4a58544d88d651329eec547089d4f2e2e1946ea6f70cd49e55073868e4f723e3c1d320e51d960ea937a825f017c3e340e3825e038a24ec387093918ee3b2863a90bb1d9442e426b82ce09aa0ffc16503fd10861c28420a8c30ce4a3053bb86ba4eeaa62c34b298952fe19e94bea67300ec99c53a380ce4e8a9fec53727f922de01c88b6a70301349c0534d839a4d3263bc38b18ed21be032886ea9770a3ca5d54b98b8e52e27b2c04f1ec953761a293e8a86f152ca1b414583d205129a5c4032695229603d88a4a533013c94c54db8a5e11e42b754618a7a5182a6cc53d06ee468ca3054d78a660cd42b691db28ad4f6e19e853f0fa645fc09b93db2309535629b80f7067a04daa69c1a725294eee2ab93baa9a315741b68796a99f15042458580a8870e942a49442a99b154c2b654cb835619cc8e348998a9e2262a64c675019546b68d6837ca98f15b4912878aa74f0da49d3539f8aca4e7a289c41b0a6a144aa62c6df0efd530e190831502fa08829e9c2450492026c9e953c5868e4f1415254c186624f0aa5fc53f02711c3618e831304490b4e38682d2a97b0dcc2b280cb0f2e19c4169535d84b22dba15dc37326b90ae615d8309057119ae31c866aa977039c9c5445180b21142a5cc04d075948560359214a96f135c39554b58bda19eaa59c5d30e6a181aa58c27d02f152be0339268a95b00249004c27895e09f461354aba3064802996d32d0341232603388c8a5071784033868325060682a54c03b0b7e4932a53c433167d4a0600c9280a8f71154a3d48c98bc22322a52c0f901ee2ad2962c1e12589528e02c887ea94316c41cd549fa3de1de2a4ec72305c1526e2f5867ea93300fc08140af815e1ef43db549795de02b4594547f8b8e51faa4ac8752499524e01e80c28fbf16fc01d87df24995246304839aa91f16b40e78604a91b14fc19e8778a58301ec960506f87ae41baa45d37f28d351a4131548980521cba931c23324c64b0aa43c42f0fe5521638784e6a9072d9455d80ad15e95206349845508fd07760ee862ea8ff0fe41d2547da8fa51fc579825316b951fe1288259160151f658d8aed04be2c32a3dc5d9118d491692280b0a8f321d40d053a583a24e929bdc05b26f551de1288af4a8eb019c43f52fb80c24bea9bfc1d326fd51ce02d83b8a8e30e241c58412a8df0ffc3a88632a8db1a74248546b812e02c2397c05b0d2e16b40eb83db0baa1cba449c89310520e6aa34d20b0ff1519e1ed872ea8cb08d4131546384222392a30c0ad0271517e29891a50ef151762b18717023a13aaa2dc809103551663b6863d0a51515e29993caa8ab045408d8024a8a7154c3b1812d0a661f22a28c2070491513e1c4838d088d5136297843aa8971b6c37185a8a893154c9db92250ad935062a785531a81511e2cb858b0dd5511620b840f0bce47c29dbc35d276d510e2e393670756510605d8146a87f148c28f84eaa87b1254225543ba1fe3c9c1ea911a9def0f441ef8ef6a873069c123543786a21e0aa1ad22b0a51503e2a5940ea0af3b6c84581cf20ad50ce2e48194a8630dc4a17c70f049715843cb424784960c7412348678a5e47bc433542d834e0b72a13c675284d50ae99f8244a8531bd48cc542786e21e62a12c5f30375508e2988820a8431284076541f868a478aa0ec0730371501ea0388c0a83715849165419866605c414153db81de4f6aa0bc53b0ef1505635a84a4a82722bc8c254118e221e5a3c4c65d0f114ede2a993b6a81f0d448f1540d8a76219aa05c6cf239510ee20d843aa8131b7c3c1540790a212d2a02c1b12529500e003884aa7bf155c9ef540186b21e2a9f0c55927c14ffe46293c0a7fb0cdc3678776a7f74ec426453f9869e478a9fbc34f27d14fd632e878ca7e709b415353f1835a0b5a41dc5370e6e20ec3bb53ef8a4611329f6c34f0a861e0a21cc41b08714fae2ff873aa3970cdc8e58776a7d3150c8f153e78bde06ea9f2c877105d4f8e8be878c90a71f6c42948b5903e22d29f0c65b0f194f7e37a878aa7bb05f415253db8d7a0a9a9ecc19905694f5e20d8460a7ab03bc15453d380e600927cbc5eb1f2d4f462f883c4a79f156420d883ea79b19a43c653cb81ea04da8e5d1cb0501))) (q (q (ReplayFast.packedGroup 6 0x5ae600d800d0185472e367853701f2472ab5bc32b2d4159062ab9640ad6b18a435056b38fa659dab58d677237e4ff2b57c62b240d5ab63e6937aad5705a40b581eead530d9417d837cad4f0bac1be566b81f659aab52c17f017a088ab51c0dd02a54a36088928cad430d641bb569f902e45f49ef53dd87120e34b2b93dcad3b1224b4dc6290d5150ce0f7943303e95a661b1969785ea0df2ac4c36d2b115a563668280ad27179c2d45691893212cab47c00901b958261b59608ad1b0d94b45c2e906f95a269d3832129a55a1eb1587d4813f08fc04f5433808250cab3ed67d2cf150b60d3933f285a05249d3528d86ba1c0494693baa35b0ad43c781970cb246b2b42c0f505010b361668242ad0717140c956818b8a088ab3fc0f5026559f63ed88c5235159ee3df81feacf314fc9bd5191a32241a413e9184acef0cd429c80fb026d502e29f80fb281559d63e99673903256428dec7d3237a52fab38c35d27c159be0ea90e49f33013c7cc566d8faa200413f566ba3a60a02b34c8c30f5a4deab33c00d002a022ab32c2250442598e0239234acc3007400780c2acbf0d649f055098cee542238dc7670a9615948cf834b06de09b493591b30dc6512c38d86792a15597691f9644acb70a9c02582a4a72704f49c95659802600240625657803e00440605339879e4ce2b2ac6c92759594e10380b526b54f5635e93d4aca30d642ac83770fb24ee2b27c59d0b2a1cb2b26c11928093e462ac8f90ac031834b00564baaf61e32b24c16d02d60912b23c5610f35022604481f4ac8b0a8cb138190ac8706ac12356418e021e3aa76c26d0dc21b64a76526b8eda49aab1fc11902260092b1ed63700ee090ab1dc3632c1d58e63118494aa5f1daca9756378492090c2f781bea6ef0d2ca04409f813e4ddab1ad2f3007a004c06056338d7e1e72b18d517011951062a48349288158be97e92f3028d18de35786370dc90ade37c82b6ac5b1284294557d869203fcabe562b8f9e049aacdc6bd01de466a51fc36b2b3528f651e8a3f004958a62ab87012776126408893faa727589c9c982a2917722ec3bc541186da5042b13c2a30b920a9ab12c14d112d588e1b582d8a7e30dac9f854f584da53d2b10c1ef03ee01b48fc561f823a5732a01c37502b9066e0ce819b28055876034808aac37012494b56198ac6054ab0bc71105b558562aa883d10aa118428884c8ac27462c8c25611867e57aab07c33f06f958363e78124ac1703dc9ff56098ac604740a956078be21ca2b02c7ad11a1580e2b2919eab8b178cae256018be61d523e6d1a306ed04ae3e6812aabf714e4afd55ff8f9e04aa41fc559107d57f629c832f2bf703dc09b55f980d201b412155f78dee1cdaafac2ef2b4957ce3b3950e8f130d6c3c455f181ee466aaf7c3470312567aaf6c5990b3e19eaaf5c36706f957a6008802302054b2e97e803f2595579e2b1811b02a557961a395e38dc61dfaaf0c5e90c5d577e00981b8abbb075c0e59094abb70cf48c855d9893e1c2436c954aabaf102404955d59e7e074c77055d387a63c52ae8c2ef06f9573e77981cd1e7d573613682d6ab97145c0a3551780d6545aa61c13d298557260908dfaaadf0cf429f956eab8f18442d455c58bca1e6aac9d5931de5570e08182a2ab7314fca6a80f72b7157062f98073037956fe31791d70bca1e52adec0ef054556ee2f28728a7ff0cf48c887db27fd56e6429919aab6f0d7c9ef4123867a048c8c855b585160c9aad9c8050fa156c61a3818901fe0a8a998c069266156be136871105b156b6035811eab570d8c1be55a983164f12911c06b2445569e03681beab4b0d941be42df80da0b7a9f8c11927e1568e40287caab430dbc8c9559f8172087aacec36f0cea182ca98559b8e2e047416d44358a7610d43bc53618f3a4d82accc0090371565ea1291eb037201dc27655958332044415c55939dc2072479f558584da55a4416876b2b0956461aa8376aa7b03bca9e558f82221c0415c41c18aca0dcc0e0558d84de0394151558b86621ddaac4c7230f35561e36f94368f131bdc3c4558584da20b41b4876d29d9560e2f58730a9d70d1ca7582a2ab0305f4111557f8dc2061415454bd819619b4a5e557d83060a8a305c3710cf209142f9950a83830704305950aa79b15649e6547980c651e2abdd50111a555e68fe84ecaaef4dbcabac5170a46113aab9c6270d4155c60b79544aadf1de48df94beaadb0c840528224aad71db41028326aad30d1c0c586e1054954fe05f953eaacf1bc49cf55658c4e05f40f7556384de464aaafc53f067a557c09b554d81b6553241dc6c91075510607f9440aac34d140a9555fa37e4612aaec4890d45556e1a394358316089a0a1c143017e50d2aacc0770379555e37282a6aaab03f407f8024a9d30d1c43ec32129d107060e0887d00e60aea97bc58b25ed182e305887d00ee054aaa9c111024d554619083171f8d07ce0d4808903e5553e19083170549553606c8024aa9709c435d5549854a0a9c0258190a45309c436c9228aa8f113c1fc844ca3f71c3c8fd554584de0092aa1c6770cf20dc43b48347232646cc13885a8aa83186c354553f8a92051aa9ec6bd055554ee3e78128aa0b1c84a825531848a54c4124471b869209b41b887690e421c6c7e355398092105a7e3d1b31f8e0c9aa9bc04720e9) (ReplayFast.packedGroup 6 0x19343258b82a7430a2c9d057db87a210c42db83b700020e6abeccb0115ca096c5ae532d8bae4cb2166c32105995f5ea6692312b215f5607b96872bf55f4e1ac97a58a625e92be8c65d11715f3e19d864b293d50261a5854328115f3607b95db2f97476c44c57c986ce1e5a45ec5bf11795f1e0ed92f2acc70a64b3157c5868e464cab5867eaf7f5efc89657c388561242271c4e327a15f0679c912d07b2450abded7bd22595efe79c83d5221d5ef688783d122855eee211844c912700a4449527d80b2224e0e5808690f3178493e4035886e00d44498878af6f5edc3c557b980da4c3abdbc8cb2f6b1f4caed557baaf65002bd9c111234d5ec63a2874721bd5ebe24a91429937326c3298d648a3b14742c048bd917a0e7abd6c13523b615aabd5c54109aa1602bd4c3450efd4b4e296854f25a6466aa95c34702fa54aaa83c3470642541a946c26925195e9ebd1856eaf4b0cc4a6697a3aa0221cabd0c8af2b155e7e364853b0ec212642a7922f10d221ac427917f09621ddc3b98305085a1fcabcec5330a5a2b02459c8b306ed5e6e1a2878091675c0440e485990b222cabccc3752e255e5e2f383c4af2b48c4b50579388e62afabc8c32b06ed5e3e2a7856ca80f4ff43679406af1b0cd409b574b86be531aa16c2e9285956be17395aeaacb0bccab2506f80c241ba45fc1cd117d5b9e197974aad7b0d3cb7353cd86be4f32a37c03728dd515e19a945684ef09dcb5e53d3805a41f20d1c067034522c6b2493d280bb0174458505187a24142a4fc531293d5e2e1a495552ae20aaa656c35d19595dfe197977eab531704ad453e38aa64f8c2b6577189b25dc2bc4c35906ae0d5465e57879e160f747995785854a4d9c151578386761ddabc0c33902715d2e19c974aaeff1f3409c57598b865d62bbec94d12b21b244aa577b8fa65352bbcc5c707595dde8df940caeeb1f4ca5f80a5068e089419093daaee75034579577180f20f2abb7c5f50b515d4e16a84e6a14707540e390a2ae2f5c5c1d35751aea23c2cba98f32ae875d0c79981cd1dd55db62c583caaed70d2c3c153e3a7c621a2bb4c55328015d9e12d8b06aecb0c6c18982a4aeab05a4baa576388220e241d085a8aec30d6445c4f8980e63e22ba6c32104da54c2ba5c33d190d5c9ebaf97272e965d32bafcb7116ea512459e575d87c243f2a6cc33929b15d6e481847511fd38be6d281d71c5d5d6602483aaaeaf0cbc09c5751aea244241ea9126aeab05b4110575387a63c5aba8c3db07c243caba7d36f08955d365c2847516e95c161a495552ae25c127c4d41d1f124c4286dc52f0a5a2de27b8c21304223dc277dcefb03ae436a6e3ce571b8e36c473b94891ce95d2e23a9449167d5d26aa485970dc95d1e2e085c505495d162969448982f305c5a95727ae4e2dc2ba1c1cb03ae42aaba0c5b128e95cfe2e183aaae7b14c42968d3a9a7f1bdc3808d3eae7747643bb5739960e2c841288b62ae6f14cc297852d17f15c5e0279716ae675ccc56657358a5e5122b99cbbd1776582c5cf57319ae6582c6b4572f8696512c3c154c78aa6531a615cc4d1892512461555ddabba5cbc0e68ee2ae5f577477e572d955e2b9c574960b15bd5cae1a49571054e0a940b49554ae531524223571f82d25c7ab93c4751701239e473825111c55c9629885330a5e2ffab91cad916a20954587572185520a9c1a38190aa530d1ca944c0d8a6214cc2968c0cae3f05ac0f6571da23244f41ed8f24a78f0d1c9e34c8b886e322ab8dc33106ed5436037908685230a44a864f9d8ed209b47ce5719829203b2b8bc34700920134a9554eb85fa53aab8ac59709495c4e2b3815cae2301c403995cc982f2c441288af6959f2b3c60b57078a6214bc6975545a366551419356f990ce2d8260bcb0d2df25c1c60b570f8b2e162c372570d8332424ab85d4c106624692b84d17f28194f661ad93d8ae0f093c56b4d678a6214bc2968d66ae0b051c012851701d95c0e15386af2aaf589caab5701902a15c2567cacf15da096c56856ff865a0cc458256fd8a9e1312a90c0132a412b3e1288255159d5bee2d185990e595be61278af2adef168c2c886ea85a30b440a956f59eca4a8422556f38fa652fcb78c0a504455bbe366966aad1702b47a842bd864e0af41214d8786865a2a688c5c90dcd341e6838d871a21341e3658d06a87b04f4a1e56ed85d20bbc13c533f85da069c99f93a6add7172437642d185a20c9aabfc2f32afd567e0bf959eadcb0dcca7c942f023d0b4616896e4add300f4943568f80165a3aa8ed19f2a3a14a2b73c6dd0efd56fe1b383452b7e17043bf56e581d25b8e35b8278a77f4efc39d553f869a54fa793c1c91e4d59061ae9640831f063c3bf56e1868a5a9e1b096a6adbf09a4b3556dd86560a02b6ac3332da95b6e025821eadb309ccb6756d584d25b52b6bc3310ef15b5607c8280a4ab17c492a56d38e3a13c2b68c0f923351dee19b877aad9f0bb4a694d5180163542b66c34f0f015b2e1a78326ad93060411155c78c3a571ab35c3352cd659da050c0a108514e2e9c596c78036005406e56c58d9a466a683c6c91a0d474e8e9937aacdb0cd407a966d26f5361e3668d86ad870d9cb4b46b98d72128413c56c184ea0b62b5fc1a706d2471ab25c3592c955af625186baad773cc48018121206d16862cd85a10cf5)) (q (ReplayFast.packedGroup 6 0xf8470e87c51c4a1fbc71394b11106221c8f087b91a211fbe3b587690e921fba688c02f116e37940258297020e03946fe8ce180ae021a66ec521071205a42e5851b0eda149c92a8e2707c638743e283e72ffe38946f294b10056221c3dc8121010e37f40298cdc99bf172c66f8e1b07f221ec6df94891c41337e3e28e250b5e0f6c02d97f7009e49a49568e231102221c2f5924f0f72389c43780871bfa00ac9b88de499bb13649014ca38ed61da4b0349b587a622da449c76b0ece3732360d7fb0d8236f23f7c5f109ae1c9a360ce371c12605436086831102224c1ed81c30fde6074bf789b529623a424dad8150d821a0c44081c311260f6c2eb86050d0e4a6c39980590fde21fcc0e89b522ea17acbf849b58eda1da433d92b91d2d1fbe71b98150d821fbc341888111260f6c6fa883310f212ecc0e9815038626d466e8ca31ced337639998151c6e1da41728e9b0e561cd48ba4ca39b8e39ac42e92ac936b605471b81c32536160c2d7869b1cf63a6c6e38e6e91271b043418881302a175c71b81c30ed61d9c44989b51946172c6e58cb9afee172c1c481691ba616bc73d49b5936a328e72083e1303a39da5ecc5b107c24b6a4dad36f079e0f946e148938d821a0c44087e9302a175c71b81e703860c6428d81690f8a34541c485cb2fee224c6e98dc707f234449cb82e505e60a5c177814719ba1a5c30189b5303217ac72f87351cc126d634b85d702c60c9418f87670ed209143508ca3046618e44da8ce117b2337c65c88770dee1afca094cdd8eda0c942938521063e146c7488e5b303249541228e8f0d4245d434882330e6a33726e9cdd307c61a6c3024dd38eda149c290851b1ca639bc92a85ed1ce239b439a86910c05345671b87c50d821a0c44087ef0f7260540e197ef1a2a374c1f183e11c79374e2eb86051ba61a6c71e4dd380b200bc0434d159c6e1f143608683110260542eb8d15079e0fb46e1d81d1cb53456bf781c31ca20f8430387330f1315fc28146c180b2605471b81e703861b041e783e307c20f6c3c487c51bae0614179817d05de345471d92c31ba5345602c8dc3269a4b0c68a4dc38712175c02c931b055e1144115876b0ed205a49cb92c3194660648dd8e5f1cc2396c6e18735042e2c0a651c76d0a4e148428d8e951cba1a8492a8ca30e6a3a5a6ebd34d258634546e38e3b1ba760647234dc79a224a6268ace6d1ca64e6c6eb4d11864a0c64c0b48938b5a21762d78e908f8b1dac3b382990e9e34423c4d2c31cad1b0671b8e091c6e60546e386c10f1201640e198151b8e221c3dc889311024b0c9a684510456391c6e98dc10136217495d8dff00e25ff43e28e3a90bb391c3b687692ff2392a3c4ce37302a371c36088870f7200bc93e46c1afde070c02c92c30bae4c6c15784510456607430286070d0e1ccc3c494b110ba00bc1c0845104b208b40e180592586175c98d816324fa1ed43dc91e129421b0496d485d8ed61da472591bb1c8d1e263b486811d291b063b387690d9a1b24360884b083a217446587891a8e0bbc68a4e098ed61d9c14c96ea9beb172c3b587671b970a643764dc780b260542eb8e3703ce070c9618dc71cfa39b434d8dcb05320a5c74a8df50b5e00ac6efc605262649f26e5c05925864d346ef85cb0712175c98d82af0eda149c290851b0ed205a497c8e9724aa3974c0d88931b963a3ca478881249e21e40888e0900e2484ac0dc7b30f72493c44388790b0612ec399872aa5f30164961934d1bbe5fdc3b587670de24aec2fb8e0900ea484c6e588930f72221ca5885831d2a1ccc688521380b2026c7479213291e03944438df50f7200ac0434e9b85323a4273ed8151b8e114411587690d0238dc0f386a89bb3175c3b587670ed21ecc3dc924f110e21e434086870b06181439986f90b5e3a6c6e6c2991a21371e0e18059258660549a697f73036221c3dc8893303e17b42f58dc71baa398495d81491c01371ebfb81c3302a175c02c92c33036220444387b91126607c2f585ed249e4c6c71b81e72ff60c9418c876910f2371c1fc93971b9a089437c870125320bcc6ae4dc7a69a39f46e38dd92576026c97c8e02b03f372c9cb8e78b037070c02c92c32fee605471b81e7303a606c2f58e8eb037607402c92c32fee3a3c2f6981ab03b1a5ca47581bafee114411587690bee1a04343948f1d2560663b68325063e1da42f6939b04861a12c0bd3970449605671b81e71d19604e10697f700b217b47438e8530231a3493152b98ed61da4393872909760abc95c580f8dea3a7a4f3ca2f0dee279a95cd2b910f15a4e3b6876b07165a4ac06c38b24a9395e72b8e411cf217b4bfb580b89ae1cc2c04c5ad0d12180ac03c65b1d31601673298039ca20f546de57ff8b964e026a1c4d91d91328ebff8ca319ba09446a1580184c61fdc3fd8683110a4e8c30185af1c495ffe3488e98affb1db43b485ed0d095fee0f28e36aff317ac34257f78eda1dac0b483890b9616a2bfac22b0d095fce3b687691c2a38ac2eb9317268238cc34394b4afe33a3c98b8e44919308cc46457ef8b6216bc72457eda6de121c9be5491886216dca488484afd7079404957e9839a019c99657e784264932bf2c043074d5f8e0098428afc3122c063857f1ef53d8e1098f62afbf0bc4ad5549f88f21924a4f57ddafba2ed43298b7eafbb) (q (ReplayFast.packedGroup 6 0x3634b198d8e8f0b1d2443787851c5121be3b587690be60b2439447858d0e065c3e297ef0baa1d2412686c10ed225dc46a887909761cac1578a9525aa073c3c28a91136a4784441886f080e13fa548cf851b511e167c28d9c8cfb3a0c3a4888d049a1db43b5876912ee1e142ea8a9d0e4e1ca425d84db055e0b245ec8067152221e433e8835045638f25ecce171bca37f445b80651ead2a762f98e290bd617cc74187c5049a22343a489770f0a1da454882af0e5612ec46a887895233a0c3e28a9500ce0934548934f11ab23544174a9591aa1fa2548c0671d061f14bf785d5049a069454a8a91110623568f088d4952b197c74c4a918ed221bc2038d4f1d311e163b48e431be222dc25788230d06493c51485cf0be617ac70f8e8700ce21e493f84bb0f0a1caa514c76b0ed21c9c39484bb059221e470f49778e92223412686c1112a0a5c2c582fb05923e144bb8db3210e387a4bbcdbd1c52073c95c486f92ee18123c2c2af034a19a432f8d8a88b7310461c86cf1849025602082972cce041a038c88d075e01c43438e3708b61e1473a809508251e1622d8e3700e21a1c2ee888d049a1f142038e510f0a36cc6dc85b10e6a1804441888123c2493c4da886f1b3a34546cf478580e239444468e8d005e016c2ee824d0b621e1444387b903ae021a22dce3700e23a0c72887c50bba223412686c1152228a422d85b1152a34545ec8db90f0a22049278a9c8f0b1a1c12687850c012a762ee8a9c97b316c434385dd0e6a12bc3008881249e367454ed47309764da254ac24d16d11b462d886ad0e6a180444191e111362f641ce83990da2370c6da4a918a421bc429283af09e24da204ac0411c8216c42ee824d012a39ec39a8601110622048f0924f136a21bc6f793711c0528a60208407256d01c6038888d049a1db43b48e8d1d3239442d88e930d2e1a0433d822b0bde5fa471449779b7a073c71447858f0a19aa038c45b0d2201c42c5845b1d061e142ee888d049a1b0433597ef0c02220c71b91e1112a235674e8e51136a37ea44ac04b26a5116e4468e8c80e32354038845b0f0b1f1471b445b8d8205a43b5876d0b5200440c99281111a3a3422d824d0d2228ac2038dbc88b7223433586c108b61a444bb8a95039e0b9c0df8e2888b71b04446807f1c5e1a444bb4071911a01c474986891d1901c644685c90cd616ac2ee824d00e23a143008881249e21bc22d8e0702923772038c88d11aa172433585ab0bba0e0c12686c10c7201c47218e490c021ab4441888110ee493c0b18a2912ea21bc70b84071bfe4e1c71740718c72223446a85c90cd616ac2ee86f108ce0ebc1c1824d0d821484292807109e2043437887670ed2225427b84f50eaa356c6ac8c3d1aa6355c9c387850a6e15a47148e8d1d3a21b40e784af2c1922563b38a911b2636247468e9d0d864d82335ce8d0e6a3a72038c5c90b562354446824d0d823a3431c85dd07061da43008881249e2254437845b153a1e743568e0b1bc201c46aa86fb1ab619ac6308407045636e40de81cf1c4935566aa9473080e36e254ec5dd0c02220c8f08005152228a4a5084f90856124a46ac5dd0de222341d78383049a1b0429085251cea390427385b111aa172473b8e7b0d1218e435687350c02220c4408877249e058c548886f1c3a1d649c38e0291ab16c4126876d0ed61da40b485a91cee1a2431c88d5153a29ec37a86fb26c1223673684051cc2171412686c1111a3a547388e411cf6389c6f793551c59389e2ee805b0ed212bc45b8823249e21bc1dc8e031c4e317437a8c589d2b1714360876d0ed605a430985a90a420ebc29286f109ce245c2618e0311c2389e0e58e1d243e38b2446ce6d080a39842e286c10eda1dac0b4888d0c2616a494080112d06389c3a38e2c9c4f389c0df82e71c69389e74a8e26911b39b420285250b8a39841d786c10eda1dac290876902d23a7c2f2888d1d3616a2843c1cb25713a6e70e8e9583962382738c76b0ece1b92736ce611cda1b042e28e53049a1db4192876b063e05a473889670b5217a41228e6b1c5139c673885e91cfb072c7144e718b8a09343b6876b02d223fc2d44e6d8d8217147298e989a9f353c32f86691ab5353e6a7865d1a9939ae1198c209cc31b04aeb8dbc9ca7178c9cc424d9ca609341e7936f3009396e3a885029caf149c28d84469ca70f3c36080929baf1b041928319044a06326cdcdf502d2172c6e38e1f0d823d940e5981291271ccc39a8e2b1126392265ed36f1c8d32ce31c86890cad093612683cf26de3942126c38b0eda0c94293876b0a420c7c28d8769064605a41c08e1b0b620f846eb8dc724aa16a42e785ed1ca6014c03c807500de0f0c6cf82e1049a366c6d18dbb1b6e0ac411b8163196e32cc65e81a50cc21bec9554e539c360f841e78dbd0d82421a6ebce1b07c20f3c2c4c5c90b1616c41c0831f06460ab4846805300f201ec0378d9f1b4636c46da8db91b36175cc0c8db70c7208dc2c48dbb0fde0b5c6eb458982c61ab415885891c7b1f9c0d24e3b8d82024270dce8d1beb05a42e296929bcf47f41704dd78ed61da42f8980a9b9b1a54302888323c2372c6f381211bfd372e01790169b8f1db43b5838b2edd195644787150ca9370e322800510ed1b0636081d91c6d36fe3b587690be61c9a360c6c11c51345602593709a23) (ReplayFast.packedGroup 6 0xc9418c82250d461a6413281d70396387c2f98e2f2cc60252132c6c115c9025672c8e891d0e3a2c1c1805b0b6a115431c86ad076e294c9f24055a6de0006379839b0d824c0c03d85f51bea000403f809508ce0c7c191805523fa47c420b84d909ae381416d81211be2012c14b8f4d1bad0156379839b0d824b041158055000202542338e57049a1d9c3b4847f1b96209c3fd8431005e1a540eb8265189a312cbe9949088ff38ac04a800103ae015434a81690de60e6c6e385ab0d824b041159303049a477c1648e4b1126174c8f68dcd041a1f021cdc0550de637d40008095049a0e6c34a85ad08fe385c02c882510fe08acbfe8e4688ff025402a824d00021bcc6fa839b0d2a372c8f08883291e075c68897f28737390c70f802f0b6e10c423f839a80ab1bcc6fa8001012a09347228e85005e16c402a8e2100c3073c2eb869b1bbd01560b4876b0eda1bcc1c585871d1e17b42d485c91d220004722802f1bea3a1404a824d0d824b04114822b00c2377434d8055010e1edc3dc87fb110e0994a588e7706ea45d49948e308b0f39143798df51d0a16c41c0809508ce093436087670ed205a432c868f0ba2161c7108dc70b923a4403086a32682318462f88830cc231422c3ce450de637d474285b100020934a5144518466116a030c6f31bea00040eb8e84800b1a2c976400180c200046fa8e6480031bcc0008db51cee01bc02086c10009000636080010733010482c400587ea0242000c451071602542338e57049a1b043b6876b02d236cc6db8da90b5a1a542f68381086216a42e48db90b1219947c98883110247844509017073200140008db10caa161c3688da3039a4cb411597fc8da317b4981807b055e47c425d84d70e0a36ea332cdb30bae174c6d18dbb00f64b7471786a9188d162639a8dbb1b621fbc6d24451812a11446d48431070236cc2e885ad0d1619641c584671cae09343608325063e1d9c19185250e2a00d43518ccb1b32311c6b78589048a011c717807523be4b744588e0901da36ec6dc82970da21b3c67d4589988e1964192831f04924b0466582350f8911460378664812b1bcc70d8e511ce602540308e6508a236f204ac6f3012a39cc74985ad0dfa162474c4825839e20922c4c76d0ed217b4342867b04561a1c2c481d7049a3444412c05926591bf604a8e731d060fb406a8e32812b39cc379809508a3010403783f11c75025673986f30ba23a4c34485ad049a02546d481d70c0a220434184511c2e16247154451846611422c4c6c10a4214942fa930300f6477c164920123e20fb427540959ce61bcc2e88e930d1216b412686c1006a38dc37e8d992cc636e42c491e111064c5c30080950e661cd44378dba8b13093436088b71b3a22546d883ed0b111bf612686890d821d9c3b4802f03ae4c5c441888523c21fec37e94a08f830a5c9d44715845608cc9608da28dfb2ba4575865315ba19a413146f380c2399223fc82524f9116e0e5805924e903568fe9818812b1b040e681d71b460fc4a86407180da022a030c45b1ca2025412686c10eda1dac3b481690dfa01c42e285e3250216a400890750cf60c9418c8687044a3a4c21880611bc608a473e92f31b7901c67288071086211fc74240718dfa01c472b83af049a1b0438a847f1d0a035434c8d4b0de6104223fc7150dfa223406ac76d064a0c7c3b4867b0d0217bc12140618b6e018422b847f20a2210c4208003111e478492787c12fb603542c2824f0cad223604a86c1045222340eb86f31b4522360e680948f8b376c0e68dd08dfb1bf474c479d80d2199237ec0711ca2395c22a86fd111a1f14742868f1ac201c472b8e51075e1bf422a888d049a1f14742868f1a9a10442198dc90f3a01b4be3488d80e2395c728869f0dfb11543b6876b02d2171437e85a9146e10c474946fd88aa17a437e87c50f3b0c9418f82450f391f16218868b1ac11e7671086930466334a37ec5e90b8a09343b683250ed60c7c0b486870c1e1bf42188e21048a08cc66046fd9ac2352451b860f0b511bce0348f5e8cfb018422b934e812b39440388e5707060934360876d0ed61d9c3b48169012a00e474985b70cfa171422d8431186a312c4b68969189a0e6c2d488230b9e184c2f185e50c1e3124623868b0c863a5c379879c8cfb3a4c04a803900e2395c12686c10ece1bf42e487c50baa19f473784af18b6311432493508cfb405c8e8867c8f8b39a47448431095e311237ece930b6e025401c80711cae0e0c12686c10eda1dac3b3876902d21c543e28e690862312c4b68969189a0e6c62386430b52208c34585cf0d063a1c3ce92770bd6387c74586fd25a91f1638a8e9300e2395c360845b08621a54623471580e21aa233ec5d50d2a4d0204ac09508b701c473940959bf619f4218809508b6171412686c10eda1dac0b487150b5217a42f18e210f0b1fc4747471592ce102c73b445b8d821714126876d0ed605a46da802f28f63a3c2f188e10b5102562188e310d824e0c03883af049a1d9c14b8e9108b60254208467d80e2395c3608ada8ccb0104360808a8cc3198432d89750e2a315a038ce371d061f1474e80711d3e3a0c446824d0e9219f43c2866512ee37c2332ce430b7621bc70f80670bc2058c1c187670ed212bc45b88230d06493c514887924fe17ac25d8e870e560abc0d286690cca))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c892487f87c2574a397c8270cc2008c00c80110712007c5348393089628f237ec3890ae221ac3e9872f0df921764138389220e0e2c1c490fb0cc20f3c1c483d902ce3c4a421c661079e00640088091104e19844218f31071621741e88f2290bb0e247894843904e19841c5838910ba210c435857107be0f6487d48438cc20e243e98843297e0294225808512d92176330808512e5210e1c484350e5e441a332c6652bb521061e7816690635ddca304827904e24423d1c3412d85059e00c8011011905960b281670f45209e233891d104b1e142b847f1867e5f7a330c661123a1a2e34587f10ffb15fc2bb857b1ce6467a3f8c68b0fe215f48a147f19d061f162af919e8f830e2c00c801107121234207840d0c52022a3d9c33f0da309b417193da8cc31a2c2b886d110d61984488472f8fa645fca5f8437291915362a6872e8f0b5dec435472f87160e3c2a785510aa6294453084f729091b4634586d107120e2c87d868b0c76247447f8785080e10142b88f13222221ac3e9917f2bb65234015872e8f0b0e24887463b8da215f431d46d18712441a360c0ef2bb51a2e47f833d0a7e1b4434586c10f0a13dc27c8a790f6629a23c2c9110da21b043c2833d0a7e582c53f87b3893257ec07b879d8faa2144259478589e61e12360c6d10a7e1e74215846b086a21ac36984f70d82582c527479d8da214fc3e2886b0f821b4c27b879c8de7085c4c8468b8d161bcc3d98a690a7e1f0443587c588ce0e243e986fc8f8315b42a88a4e8f67119c38a8a3a8de71a2c47f86d10a7e198443586f30f3a13dc369891c8f3b1bcc29f960b150e15b42a88a588da71b4c2b646f38da2119c27c87152c16290a368c6d108ce0e2c1c4840d0de618942d1876f0b221b9423387150712244449289030d921a2c88b46d188ce0e241c5840d0de618943688785950e582c53446f38da2119c1c4838b081a103c2cc85910f0a18bc0f581e9123a119c098876f0b22008c00885a302061b9415487150de628ecb5889c68f0b119c1c4838b081a103c00c80110c56022a38ac541289d1bce490846d12151b4623383890de61b4443587d3086a1bf6a5f80a50896535451d46f38aa2242a369c5510a9e294221ac33d0fa645fc21a94be8da314fc2b646c1948611ac52c468b886610c4ab74665a37e5232330c7d322fe576c25791848caf1af4077955e8cab1da42ae919e8c770e247288579233d173e3a686e68b1312bc1cf4587807a54e2160c2c12669161609785850cad160e2d9860489830cec32585310ef112ae02192bc88a3085cc08439d8b7a0844a349248849b16cc0e992ac80ab00ec1ce4001849a015473386c100023d949be844304cb0c9418c8224849b000412683f926dd093602a8e72845b0cf48d2948c80ab00042e5822d24b2015473b422d8002172c360822d04ca225426084ab1b360004bfb85cf049a39646f485e30bd200ac72e84511c3112ae26086c10002172c13288951f320a6411684672fee173c7b2820d071209343b6876b02d212ac72f8de90b5e00ac0eb869b00c2374c70c888524ee1fec72e826328ca04841158dd51c020b1ca0e44ab82d200042e58dc7098209940eb8cdd00025fdc2f6869b0d823e6426081d704ca0a64116805508ce173c7b2820d0722093402c84ab010e1ee44438cb907ce498c65e44c18d8200047cc8265053208b47b2820d2fee172c12681691b5a36e46fa8dc70bda36cc6d1869b1b6e16240e6871523d9099602a8e30845b0004bfb822d0eda0e243b585cb24ee17a41328e2f1c66130434d84670d8211543518c508983015474242659b7a1db400083890ed6172c11692772fee17a43608f9905323a340eb8e9900b6015442e9268845b08b402a80010d361a4c1328e871cf20ffc9b742658002160cbfb422d849a0004bfb822d04ca015426085838bc63a12260c05b00025fdc2e7824d0982387c7118455076e20c44229481085638741ff920c8983015412681cb0f090996192831f1b4636cc2f182451b6e11541198cc10c1e334a116c24d045a09946d18db7039a1fc2132c055049a075c3c280551c4108b6000822d03ae099470e8cdf1c2909960eb805509560934132927c895700042e586c1005637cc44a8e3084cb0004bfb85eb049a1ecc3dc8683249e221c96a93a310f2160c11586f91bb238d2116c0012fee17ac32c838300aa173c3608f9904f63d9410685cb049a1d7c6ca8da31b76058c0e68da5053222546dc8d9d0d5a1cd4a5885af3002220c440822d113621dc92786d30daa21e493f853709561304229863b0ff9015602a8dbd0d8200047b2832506320894290831f0f3a558204ac4030125015604a805508ce0004bfb82651bea17b435142658d820004bfb824d04ca178c2f4860f16ce2b642c38455039638622c3c1cb1c45099636080011eca0c9418c8225014a01fc23397f7049a1d9c3b484150d46483433994ff1cea075c5e18c3718423104621853f067a04e4b0293cc80ab025403f84670d8200047b2820d2fee09946cd8587082a01522c3c5e30bd239e470e847f80b2072cc0842658d2a1b040eb8ae4812b025434a86c103ae11fc5724095800211fcbfb80950bde01541ff8e1f0d32072c132447f800201541ff84670d510e6e74c84551cc90256000805507ce119c1ff807f2fee173c3608f65049a) (ReplayFast.packedGroup 6 0x15b4439881f2b2229441978a99281e254a688c32b2b2133ee299884299970cbcbea4c61867e3132628c5a715432484239890a91db0cbc198832b11ba24acac388ec94df124c8a1442d885a418251dc6fd12a526de1c58389136e50ec1e989f587b63c224eac745273d26de1c5838921e221fc88d45a798c2169a095d5fb01ee04aa453c0a52899169e665940f199631442d38925136e290c5228a3b2982230c40a88a6936f24942d3890b0aa211ac2b7886b10e645fc40f89b71222530449549b78ed22a845378331281a4ff44d089d514a227d441689b719bf0d5c1bb4cddad9a4f72669c46b0add332ebcc85a6997b255437e8aa0935b0dcca174987938e261ca30893a926f24dca2b89ac98c3008c00c801f0aca53241b996e52d452496298852f148919861b3922d0f2a1584b7d45a78cc21da42cf80230b46007c47d83670b4e24ac1a289252d2e57ac17796ed064e53241058a7fadee3092492c5a71256242c2a885990032249453f81bf284e19d40a8824694ff23cc1a295eb11c2055400f88dd0b32006406e88e9037a066448895e901ee4e7c15d8a7f1fa924960aa88dd2f3630f462388ed108715ac8ed94568b4f242c2a885a7124a32f42b3884318c132f62988cbd05de23b4660d1ef104132f6af5834319731bf446e45a79216169c481841b0aa20d9ca1789171222126429887610ad621a43f9812d18c3055446e4a9d90822a7447f45a78ace169c2cf85990716006400885a3197212243128c612ec623b4045833f2d8532e61b3942f11fe13ec4204c6184f61dbc2c880230022168c3768107122203e43678ffe98bf15248cf46618cc2311446e8c518a9230da626c2f106f9198662288fb2f36242c23786611255312e08897d4988b31144814c4982e209a4b364c4785c65842622c46b121530f6299852f128930e6000901a986f1da4b014c358a725b12612c34f0efd30862fc873c97b3151ca274ad9acee214c25a4a9d8c4a51c221dc46d08752a560118011020129a61ac8a6895230d440a34a8d85c6418a543d6552981294e19f8a5294ff008c00c82cb25cd29e62a3937694e709b41b6961694d30cacb4f96a094cb416c0e58ede94bb1d9c2a5919e94b3468c09b4a55a20e10dc7bb4a5384da0b8c1534a518662564251bc26d05c60d8416b4a2f8c4a1aa24bfc2f302fa0aa24bdd46112df476c2b848a78ada154451b487781ee28ea323d795299912b637e80f714e50dfe1af93e282c305848cf417b94e61bf44a641619d060e24728800106320c8c011801112de12bc5288dfb0206041c152816102f6055c27e417b8002384c1c58e65071239442cc80190e660b9c3a882f31d1a06fc529923282c325bc0118011071239442578dfb020e3a0c1c58e650032058427b8a5482c312ec18c8001064625bc0118011071239442578dfb020e0a945288e830b760e2c73287670b3200641c78a2f079e12b455086c312f613c474f85dd114e0584417887928e638a46de81df037d05861c48e510002384c01d816106fe482c43b817b0c8e3a4a453c5dd055e0b1c3828e29114e20cc43c497b8ed2000470985990b461ca443782e51c5207144bd44ad89e60c640008323004600441c48e51095e37ec08382a5095a1d9c3b485990b461b245468aad12fe1bc439482e3143e27e61ac94c692ff1d9c3b48aad0632000419182a51c260e2c1c784f11d3e1bdc33589f9243e102c1728e291b7a071c4bf4a2f8ece296451886c9145d25be74183891ca216ec0008319064625bc52889cb054a297453283cf14b1299625d83891ca20004709803b071639942cc838f00aa208c415924f0f4a05e40e188791c5221bc9c384f094bb29bc3b48a770b32168c5328727301d29661c58e6507120064008808d3005295639980011c260c64191827b054a1d44179930f1d1a36f40ea923292df000470983190646166400c8a5113960a94173875105e63a344b781bf14a707247144a518002384c011801104f609f40838dfa949f0e341c78e9d0a512906435917f27f928a61b695ae93ff56441bb835913fd267607b97ac8f8348942b4410b933a1f0408547c58a861d9c3e2410b821628a40858a3d8a863f22345c5430cab15742c0410b82161954420892b0d16237232ac5450ca9224e524940d1351042e5208a3d1082224c2cf85990cf6293c5228a5d155a11b40854a4f8d16055c46e4a419082293a51ec8410e2a224e449859f0b3219ec51e84871456289cc038a34947b290451b8a55147a2972520c59f0b3219ec5208a4f95321a2c0ab89529483601c5568a49147b19247494a298ece224a4dac6fd1255267642088fe92ef46e4a60497592ea2904329899c92eb1924325899092e7074c0e290aa92db156c274496986c6497a4b3c5b92fcd228610994a89083210445048d584223de245ed701118522de1ea8ff6916300ec45e48a187120e2cbdf489b924224ac32588e491270e341c7872e910b0d841be96e1067e25649fe893a90bb130449a482788e6252237ec6610dfa18ee31d838b071a0e3c41387fd0aee15ec1e88e650a51209e741838b071a0e241c797bd0e5f15f42bcc5790a5118ee1c583890c76119cbde83890aee15ec728919e8dfb19841c5885d0dfa0f7c1e888411e451bf642e88270dfa209c33083cf00321cbc1498885111b0f547984885904e)) (q (ReplayFast.packedGroup 6 0x32437e486580460e248818011003e264421b80c51ee51bf62db887710c918be2db887710ca21dc31783890716103c0a2907d019300441c4801f281e45340648a550dfa3dda317c5910b6e21dc2cc8865068a5ea43a5862f110a56ac472892104a623a2432c975229916de4328155002221dc2c88629032241f4008801f0192518c7bb40358b6e00d243bc159188a2472432c0230d4d1de61098e928e2b1e9c3bc46fd84322642379c3d707c63c1a0bdc537093203e4a034023804624740ab817a84cb15dc52e416182c2293a0bdc023123a09940bd848b0e29099637982650df910b60e881c503a63bb2132c8dd004624740858011003e15ec2bb80c304ca467c21680ad11c910b61c4842d1b9210c46e0426584ca467a420c001043d1bf64a286fd14891f1682681cb1da11bce01187c51239167e46e86fd0f8a24aa256c3592efd10b6085857f021637142bd81958aee467a011c4ad0046196421688651206210447d40238b3e21940ca8e73095a004400f81550186008c8a68f7707122954379402386c6164401180110b460d0410095ab043e0c9c1488876911b08fc1434877adda064a432c4ad1889169e17a95a48a9b441c446912482cf059c4db442d82f6169c498419582f6169c49885530ec6065425688ed08ce1964bb088b90ade2804185835d10d221ac4f2917d107a1e1c502841b08c211743e480cd097a58245074195832a12b40bd88ed08ce169c32c838f126222e41ae88f2871f0cfc5464195895a05ec2d3842d10ee0dd41c78195155a1bf42a6438f90ee10b425688ed08ce154c2b7886b0fa60e3c521815512aa32f4a308a7f13410e3e43b81550cb212b4233887711da22e42a9856f10d245f43c388650de221ac3e9835d06be0e2c008838f003e24dc06191d5130e535c49f894f0ac604742784877885a12b40bd84670b4e196443b889a832b29242c88011003e503c53f80c912ba06544d480ad1f0624961098f6691db2494a078c3c9137290c50c8841154d21de216817b08ce12b42d386590ae221ac3e9917f113621dca078a7f187a261c9bd976112b9226e5008a23138614bc2a994d71042250ca078a1e9127423c0e6905c885b05ec23384ad0b4e19642168877281e30f4bb0895d1086277a43bc37502f6119c25685a70cb21644008892513e20cc4bb08d151492277c44d837713fe0d5c4dd8a610aa2106c2b7886910d620f48bf8461112603341a68201274e21da44dc81922fe4ff453b48418a5e5d822a6ca2302aa2572216c84108ce10b442186fd13b110b6216893b02aa270a216c4ad108205ec34e8591004600442d186ed020e10b44a68155141510b6492838b071203e46fb8ff31ff240348088df9202a0f4c36784a7146229142a6842c9083503c54a8841129a24ec4a180f92f5240243a78fea908312b40bd940f187a2a5423385a7071221044ef89c71396154c07b899d1fe610dc808484392de515a420c4ad02f6503c61e84670b4e503c4208a6112ba277c2a888428b3f05ec2d3859f0b321a12442c2f505de5bda43bc193044121062a98842895b12b443b815502f6503c2d38659125624c42988841117112b666e887702f6169c32c8d150aa6221429988b90ade0c0443587d3095a04da442c17b0b4e34542a988770cb2256429888b90ade0c041ac835d10d6250c49f917f0eee2534bbe82eb110921de1c6838908ce2f64b94885d997224aa420c35911f505ee420891d2bda31440bd467fa1da439439a90ee82f705ec33f95ed0ed21594420891d10ba317c52e89750926453242ec57110d645fc3e98c3710ee151c42e8959142a287a42eca3b0dfa2172420d5ed1a92210243bc57110d61f4c44d893511da518443b9176926b24d44cb80f722ed23b612f89529137250c4c69461140105ee0aa867f2bda21040bd94dd113657b448e86d3108219fc0aa817b068a1e0428197a92dee124c47682ef21a5226eaf688410cfe05540bd83450f022474b2b83890ae221ac3e9889b1322124c52a489b91365184481489b92a619344a2417b8b22168c6a4891d0da61b940bd8cbd113645cc364892a92eb25d454c89a50c9a29126a6d2830fba228233fcd4d0b3e166433f95ed0aca0d343b4838f028646c2476c5990b220e2c00c8011071223b26a6c8dd10821ff42cf85990cfe26d400f8011018647540ae49b5ad9a26d26a5d50f06f935262bd8c3691db18bca9241398672085c09c484191da042c48e88411a9257b43698c370b22168c2a386e52efa459a6a4c6fd125621042a38c372bd9210608584931081345655686fd12b923b62cf859911da19ea4f8ca1f2ec22ab24a4c001064a0c6411048ed82161da442084930aca317a420c10b123a16642c8838b071257b43698841081e103431781eb15424362420c10b123a21045158a2708e6450a413c3892cae112a369c5a70aca0dcc61b852b0da653e4be4942f0de2209c2a389211a2a245c2a7856b10d22154476811111e523b6a598910904f169c1b98c370a561b4ca7c8565245a50bc01180192dca5f24378815502a603344da865912a6253c49f88270a9e04442b588692c2a2522369c8fb13e230dc29589ad0da621ac8bf97130ed2159462f8a5d120624ac47694169a2b11e44814a7b8662505a50ac4ad22ed27c61b9942f29f2169c53d8a1513e2169c2a78c370a56) (q (ReplayFast.packedGroup 6 0xc641108e29063e3a6412286a1046631aa0d1ce3702c21d244378e2901aa000470985b300ae399495c85eb28ea3a620bbce3702c21d244378e2901aa015c73285d50002384c2d983db257217ac74c94af1ce605dc938947282ef00047098833110e160c3448e9282c305846de80d500ae39941ed85d50002384c0bb85830d2e3a4a0bbc3db0002384c02d802d271e221a0b0ce9f01aa38dc0b0817703be024a0bbc0571cca38a40358e3701aa05dc0d182930b21068e03580011c2616cc2fc92bf1d3a19aca5881a31106039490582c51bf505de02b8e6507a61fbc72841619d3e015c73280011c260c9418c8521063e0c8c2928e0d09e2130c0b08e2905c20ac41108e93042631fa0b0c0571cca38dc0ef806d187602441e980431ca1035600081d31c25015e0008e1300ae035474681c90df9035602b859f1bf6070c3c88e9f1c6e00047098319063e1da419185e725663a74155827d01aa39442578d0d1d06489c3a88d0b0dee379c67540d5a7963a0a02bce371d06015c06a8e8d0bce489c96893cb1c1a37ec0f581211b79035602b8e830f223a7c71b80011c2617e42d985d302c205dc6fd82c52416220c06a8e7307c636f495f866b0d36180a06ace371d06015c0008e130b6605dc6fd82c52416220c3f088030f223a7c06a8e990c0e110c1e38dce8c0f174c2fc947f0cd6602474943c78002384c2d9842b1d26086465941778002384c02b8e832702162c3d08e9308560f1c6e78033043205dc15687e11bc61ef4a3543c780ae1e840b084431ce60f8c6de806f052505860008e130b66015c74187911d3e38dc293851b02c20f1c7068607058a37ec3d0844d259e0a4c09e8dbd020a00b49ca46078fba482c3418883257652c47148e9d02d6171c6e342c58002384c01b876b0ece05e4a37827b1d3a1d3c16243c79d06015c3c88e9f1c6e0004709977109b2162c98e93811d3a37eca58920f28dd05863e38dbd02c23834ae480571d061e4474f936727023a742c587a129620ab422188871bc64e146e74161878e3a0a02bce830f223a7c72881610ffa36f43bc80571d1a181c1e38e0c8c0f181c0008e1300763382303c5d30002384c2df803b0ece1ed43dc920b110e05e4a58860704f63a7439986e880af000402b8e128ef31ff46de81610002384c7288e83118e3a3402bd2271c1a015c3bc87de918f1ff46de8e7302c200047098e510b7e00ec74187911d3e174c030869b268238a444388a50f72136404380571c191ff60b087fd1d1a1f1e03780011c264cdc1498e990f8e373a0b0ce510002384c4638e8d07c236f403793371d320a4c6e7933b0bea38a4348823302c1231e7288e831c6e1ff46de83df1ce615fc72d47fd8bce39447418e370002384c18c832300de07ac98792b51bf60aac6138e9c8fdf010c92547919c6e1fbc74146fda3fa38a231dc76b0ed256ea2d1c58b0e4d167e0e180011c2607440e28dbd2f7238a22c8ce511d26000470983250a4e0c6428d8dcf044e113c10c8c8a826b03dc09a439b80220894110809b23010e2e1b3964684cb1e44393419586420c5c151416183a60844a45410baf6218d2001d2fb0006231a011c32f2b210046011838b00222474085859f0a8a18ec3fe8161144e15dc1cd919e82c3004448e859f02161514132810b09f216442d186e5032a14840b0459f8022167c48e46d386b2154cbd34011802223ec36988e911ba1bf461b89312fa624ac52e88ff06b21bd4a63852d12211bf601185150a96244449583312fa620ec49886f10f251b4e00888fb12061b4c37e8aa68da71b4c498490386b2240cbd2892a920723a4a0788dc91ff158c48b48f38a665334476d23110ed23a62b3801123ed23961ac971a91c319a49f1489ba3b65332442c55d0f2521de19796a090bb07446db401f86da1e62008c02300222194498401182b2247443b89030a5e21740088921003e008c2a9856f10d245f441e93f511d24a4c066890b0cb64f5a43bc01f02aa26d446e48658aca48b242ec01102b22a8448e46fd8046032a317c3610c5d19862a993f48b330d7cbe8401986c6471a008c01f068219842d3801f0682569400c80110116166400f83410cc25a9c37e91f90b220bc40c988e1153a1d44413d593085a075c84746fd803e0d04b5380230b320d8c10096992a61198637e86608f2b1f049db46fd803e00440aa979b2f5229fc1a0928b0532569200fc15511ba007c43587d311ca0ce4afd8910803f056448e801f08ce15c2330c15510b918be17193108b6f1b24bc1438da0ce074477f4389838e075485941dba032074c0e2909482cf489491740c9868a5a5a047c3670f2900d619c95fa803f00d4413801e806b007c1c683892e51007e0ac891d003e5d6c00f838b003200441c48035223a4404064808f02cd03261c4803522020e2c88e80c9003e008c2cc85a303b607ac17a82e91e52198439483d5146a279c8ba41db806a434a0b3cf2907aa23fa064c035003e0e2c1c4911d220245141e988fe806b007c01180c90d3e059c01a40c980461a9400f85990b2225d4318862d068a169a01ac98f144a1934515401f8b220e2c0088389003e0f3c43b85b70c5e1044064907d0322076c06286fd10ca221487f80351edd21960118f73042e2192442c68912411bf6011838b071244748a59101228a5d0485240c990ee) (ReplayFast.packedGroup 6 0xf2e0ac83ca91fb206443b43cb82ae0f2a45bc701230d0f2e45b83cb14e222dc4a588fd0042003c08088b7140e245c53a8939273d24f600b801d2992037249cc0f51fd61d2480448fd939222de1e58593001e00842d286ed020e23f40ab89c7127a53e44938537116e270c49c48b78d9e22dc46c493d879623f40ab89c7127a255c19886cf127226f4b3a95fc92af0f2c47e8157138e275c4ab89f70a720d544dd493d927a275c4ab96df13ed24f649e955f127124f64e5955f1279272e13491ca938f26fc4a08a1b138e14e436787d510a2466c50689c513c209a4a0549c582d605bc1b5811d0e2e0b824dbc9b727f923f60ab87de916f05ac7eb81691f9e3fa417681c512fa245c4c047df81ee03e449c43cb8fbe15fc27c800f002e0234486859b09ea0f2c2c983ab0042041c47e89c5120203dc45b893891fb15fc27c800f002e02342cd84f50796164c1d580f9120223f245bc54306a222dc0a349019202272c7fa83df1fd9272e1ea83d91fdd240675e8ebb07a23afa3efc1570fbd22de007801d27ee03163c080c48fbf2364010800f020223ac2a18593066a157c2c089cb01ea243445b8901075a05ac0b48fcb1faa5f540958f531fe2018c0e380ad07261f7a45bc90d0b36164c0078017090e23f41d59201025622dc7f849df81ea3faa4ecc4870b01272e007801d01825b34b3049c7928259dc50349c39256276a4ddc3352d5926de46289b5903e5e424d8c00f004205bc0b495c293531d9c1a891b2934b267c4d0c9850d96268a4cbc98501ea24ca4c8c9910f32145428f91e3062e19024c8c313063a478c28c8640923b1c7c48e498f88da4f5a4c6c6750f35261e2f3931892eb11ec5b7847316cd11ee23d846f171925be0d3921a92cb2eb45d886f7168d2576bee8af71602192458249598a6222e24aad0251fc2048477c4953928a58da00cd3030031253e12496490f6925360f781db12bd251600980090185250e1369404927f1f4cafe493b8a9e231a49bc4a1022a13aa49ac01b002a00423ecc71f0e32160a3c3c35927be1f6443b44538ec6114c22a87c911961e1a498d5ad001a492a3d3c5530a5a1e9c9fe492b865e296443b492181de5ed248ec5610f25245e1ac8911865614fcb5647cd865e1f34afd490b8d965e82481c53901f62b6247fc02d038e0164a4a931a91f7179435b858291d3072c96140af812e02bc9b948dd8e225342464c0752405231e296856c91070cc4a9a487ba316294243cc4990a9e131a191c3230ece0c6400082a30dd921be3968f9d0e4d217602483ad0b8e1e0a008c0112e5520d6008978a90670044a94482f80225cba3fec0112ae11f9e00897048fc30044aa247c7802255523dec0112c7d1eee00894ec8f730044a8447b5802255323c8c0112a851de60088fc68e2b0044aa8470b802252f237ec0112b0919f6008950485a70044169463b80225382303c0110e15173e00894548b530044a25459f80224a122c8c01124ed160e00885a8804b00440124483a4021654214445b87ae120c33e445188a23ed422b912888a3115422c8fa687f714c42a994c70ada0c04b9d43c78a62154c38a42cb8a6e501a026c04d2e7d0b162f481e32b4d068eb848818834314fcbbf4177800236841098db482eb08cc014845a81ab07140e88da280af000442e8e1080ab3a0c06a8e8d1c6e1d4402a80570002384c0e28e2902ee13fa0b0c0430755015606a8e8d1c6e0f1c02a80d51d1a015c7328e370a4214940ba85e510de18ec0b08e290596178427481a1058905d602a80d51d1a015c7328e370a42149474f85dd02ea05dc27384f11c5206840d1806727964cac2f18dbd1d320f6473983fb1d2611446e741a180ae3994033805501aa3a3471b80011c261da40f58dbd300600b41ec85c325a239cc43d8dfb1b9e08442c187dd0d060684961822b1d321a7434045838002384c3b5876728de05cc74e827b0b9d0b169e581a3a54a600a0bac4ff1d0505863b587690bca1c9a02ac0d51d1a38dc3b4816109760f1c02a8e2903c236fc621980f187d01560088e3700ae399406a8e8d02c20f1c3b6876b0ed205d474c85e300aa068c2d482c514650f1e3a88e82858b12ec3b587690e4e603c51641a38bc60004709876d0b8618747288d4d1d25015600880d51d1a05d474c85e302c212ec02b8e651c6e0004709876d0ed61d9c3b489651882310c95985a91d3a16ac2e18e5100aa1fa496a82af0e021cc474f417582ea19640cb8325063e09147354175802219640cb80d51d1a015c732876d064a1dac18f8769048a08cc46489b1198a196cae38cc282c3035474680571cca38dc0ba81611d3217640d188350fce05dc8368e2882ef14842928176834721e41dc8e2900ca487c7064161802205d406a8e8d00ae399471b80011c261db43b585210ece14942f1816112ca310495985a91d3a16ac2e18e5100aa20bc43c8e2902ef487c27897b110dd015601d91e124160154367817882c300040b08e1282eb035474680571cca38dc0008e13187605860f081eb1c5236f443c802d106a1eec93e40d59d06015c73285d50002384c2d985f91c6e0c943b583190ece1da406a81610e9221bc71481771b7a068c1e98e51257e3a7474982210d2e084c16291bb055e4b543f48683241622040ba86030d961b3464e42c58002384c7498213064a)))) (q (q (ReplayFast.packedGroup 6 0x2aa4551960b14e90d0e2d0801711b221841a183cb065e003c01081030b261af414a88eb1d3e0d4c8d94593879605bc0b482ab062650bc1e582f30b250d0e46c886106860d642d086e7a73e24b21a1c32f02de05a41bb88eb10321af43e995db01de166c1a182ab11765354197837710321f4c40b917d1246252c52586e70ab25002430c01711b22184473c35906aa2aa44af89f690c31f34538470f91b20cbc1e582e713ee0d541bb896111b1168600b88d90b420f2c179870f0e86164c007802112e2040c1a145938a7e156c1978593001e008443094cf075a040c1a188e706b224ac4758923095e443a491ca3910622652473ca471062269a430c861153609844c0486186b2258c43b87cd068e20648bf8a6b10c2265245dc3471176097c4cf960b132922ee549960b14d5169640c917f1299168646c890d124e582c4914319953e274cb588a6c82bf0d1c32b401782be23642d0801711760c641a3859a863323640af85a10b4a59f418c893f127a239a22dc45708b524f645d853f02d20d1c4d583572de25dfa2d2c0171245166e4f887df2abd0d0e0b781692619005e0af83430aba504400b8021127a047c15d434382be0dcc2d2837507961da42c9859b02de20cc1a145a18b420f2c54088d913ae2794538896f8932240a2d0c15f0b420d1c45d45a182be16844d1496190321f4cafe8a7092430b944b745a184be094454b893f137108d60b5816d046a168412248f18d7a206449082a88caf05bc0b48639854a195c151415f82be0f2c2cd85a50c721cc417388f1079626c41a388d691e305a446c83cb124e227e1ac832f0a7e258231cc15f0796227c1798021002e18e408f88d902d605a4478834712f227dc5408aa912fa1c04088901d038a408a4bcc3cb125a258e1ac8962922703dc53a48f182be0f2c31c88d91226235c1ac832f06ee205c8be93bb11e125c64d1825b12f9258e197816f02d214fc475953d1255227e0af83cb0c722364197816913620d1c44f8a8113da2a0c29f835512c323ac9ea892a913f227c46bc9a704b600744c0489f86b20cbc0b48377102e20648be87d3277627dc4c4822d297e0864834463982d60b9c4b1415f91b20cbc0af892d06b2258446b8a9f14fa155c3e6891710ee08b447588170b6a45f43c694010c721bfc37d889e92c7270c16e4961925a1e1c489494d924e248c9e0890c92971574a67493f8aba509a49cc3312a061dda499d1d92f1d24664db83092395241e298958a91d7584c1bb48b58df21cda373d5fd14e9031679c903d0242402200ec907116a024447b86e7052a007446c88bb125a21dc40c893f1219007645a86e705ca23c4471809111ee241c35e801d124e294440c917f2f0614c44b0401d916a1b9c48382950536003c00e80c48dcf024448388b50b26169449986e711d623dc1768743079623c448c8355273e24b42a99791103a2054463890c8dcf1b9c17c836b135124ce46c800f11d6238c0108169020203d45059010920f22d404889331272252c4a6896112c6236447582f906d6241c18496ef1219241e048800f02da00844738343129e241c32c8675125a3e4443b4963929a25844a58939116a0b944788355001e00840b7816902062434155970b0696249a4b0c157123125364a588b5129a2584172834b117623c449697451219258649988b501220be44a6856701220dac4d4815c92bf0dac0b5816f023a52724a6c94b127224cc45a809102d605bc4a689270a625f4c49688bb06e60d2417c88eb1042242c46186f1102a0b84bc7811d122525360489712929724cc4914939812223da499c8b505e60f2c176809111d623c40ae8269286e249c8e5890c924b1d249cf40c58a9603140a3491f89161aa245dc76906e646ca3efc7df1296272245ad71f2d5602440078017011a18a41a1475f8a962a421bdc377116a1cea1a1c8f70633238c12f891e846b08d44c189af04be26ca11ac235131609644cd423584a2094c509409186ca0242107c23504663e82048c0910686083c2c985a50ece1b9c4f28e9c841f024418c82f5041e0dec4af420f81220d0c1e5831905ea0bac1bd875f0ece1da40b4896112fa26044b88963066e14c4134835d1b2e384c1078213101a22ea18cc09106320df21a1c0910632313404883192ba2024418c837d01220d0c048837b82d605a471481c51c250d0e171897912c616943b4859b0e52260437b8e9e812305b40b78091068a0c9a048c09102da05bc1bd83268123265c8d989250122266c4d18343126614fc19f898502d225344cf83cb133224e443591791325253619f85930b4a1ccc4d086e721d902464a6833f0b26169404886e7134a43b2048c6270c4a02424a6c16b02d22532492c925236502460078017012124961a189e7141a05a410b8924941b003c00e80c0932f279c8d9837b2e3e0cfc506895f132e2612506d71f11be05ac0b482130f89282e1098fd093e327c44e486c913a5279e4f391b293c327845324a05a0a6073483f4a0187ba499a4ffd06704223da24cbc37b06860cfc0b581690f8a0084007810102d605c40e281d1132e3ada4f8c6cb0d9e29b24f3c343067e236449388eb0a7e59a4a4649e59246249c36588ea93c307440e28ef0938f0d04baa494b81ea252a4e1c16b002e00840b79623023d255eb799672927345fc3e983372321) (ReplayFast.packedGroup 6 0x25446d344ef88ca13142968557097626f41c1894709f6395427789511b5d251e23284c50a5a155c1c1894712a315b41c08387070621a44358855109e131c09084b2928f251c72a84011b55251e1f383eb1b5d13be037976d09dd131629685570ec60e1c1c2906088cb26f41c38383070a13144a8895b0a9e274449d86f110d2542c41e88550cb2131c08682bb019a11944a344c5a81e13144e089bd151e153c29b83870706273c4e8893b13ba1bc4434886b10aa213c26384b1021a044455289fd06d60b9c98849d1870e0e0cb7e91dd127527060aa8537139e1d844de8387070a27a44f189c113a20cc42a788c720c221cc185950093c7246c2a789e3118d246e4de891a93c70e1c1c1838510d221cc42a87f3103e131c1858305021a04441bb88d713c527a64f5854f13d2231a4f5c9bd142226c454249e98a6e1d841c3838510d221ac43987f3109e207c185830509620ddc50b44c5937a0e1c1c1838515162aac2a788c710d220f442a84c7098a043437882bb2a16033432c846514b5279e0cc82b8896f03e425b49bf81ea2402258c381070e12c24dec9bf137912de36684b693cb571431649db8dae18ea1d4c3c52406162c00483a893b301e490049c9878a4f444e449d78a7a26ea4e9c3a7074a002484649cf87020e1c9fe86cf24b527263388884937f27244df49cd8d9a240a4e4c381070e243c3cec53901ee1e74afe49c786060ada4e2c26d147d270e1ac87cc937f055c46d49bd82b223e24dcc8532bf526de2b98582936b15044ec49b38c9252324d8c381070e1b2429b925b2981203e29b880e89631b2429b84b0901f0e041c383850ec21b249de880e89730cfc93c44b7896e141c25c48ff856223fa4d7c13d2db6041a4b9c9731409086e10d829093571af48bf89069353154410749a78f6a054a4d2cb8308d62e424d1c6bd0e792686100831504e608848d880470049267e60097311ae9266e100863b2ae659924ccd4c32b01265e9bd95b3230d26563128489082d264e9fe82cb1186142440a88c6931b341c6878d850d9e36424c5c61502fa45ecad493c5040a1b642c149898a624f249db498585e204124c1d0af056240f24a0c04b2d05003e00789408dd7003c37547d9801e1f621cdc00f073526060079692906b003c41a482f801e20ba4bec00f2ec51f9e00787e692f3003ca8e47c7801e1f1a47bc00f30191ef600787bc8f77003c3dd47b9801e1ee23dac00f0f691c2e007870a8dfb003c37e467d801e19f2169c00f05a518ee007863a8c0f003c30345cf801e173a2d4c00f0b5121c600788708b07003c2c14025801e00922edc06325ad05d62ed817481230744779401d83963b82007c00f12f20242007c01d001e096c47b48df8ab647c200ec8df003a25e6106800e8393415c0e490b1038e3cea0e4c1d503923bba4b8c55b09ea533a4b5c53123de4ff24b1c18129c52586981975292bf4f9ca128792929b1bd49df93de9283036c06c80250f7a5b6249ec627126f07d402081ee82d305a401282070b3e42140de493584e65082188c1f9062124b603d92d89257172c44a492792ce084ca3449238abe533a457c5310d9622bc4104913801a002408f490daf96515a47dc3590ab21e344da88d28f770b9c3dd43238ed60c8a09ac539026903ee07d8c348b1300e42c4487f87ba21fa166c31b059923a602c88e882df05bc47d48f18ac624da473c3412b55238e1b8898c91b3003449a48d785ce29ca192c31d064922ee1f89336913f00047074861800236820cdc16303350af61b482bc8fbf0d249c947bb86d21eea3e2c31b2e991bf617386fc8e2b5fdc9c4429180020a42387c3611b0d0c9619287148dd715843ec87968d7709d435d46e786ce50ba32bc5310a5a316a2d0c20129fd083ebd1856c801f238c4e3800e82db083c7de82312169005e0cc8fda801f238c0b681692eaa45ec1a7834d002e003c50d85a1128116963b396ca8b435ac4503459b86e20c9a2c9c033248a49321e5c1c503a642ca1a1c7c5038a07447714319869e538a0b5c78106a205720afc5430b0100863be834b0dd5005e4df800f801e2364197802113ca005c4e789d70a66241c46188c52fa6205440f89db2f1e56444e6895f1379005e010800f11b2057c00b8a8882bf279419785330632057cb7783092d59057e299832f14e246a447588c306b20d5440a8a7513d65e3c4af8a628043236419780210a66057c53889d72cee1f4c43588991502239cb56415f82be27243ef91772f9a1f4c4e6881914a227144de415fad6214cc3ef917713761f4c1aa886b13d622644e28a628043003c46c8a89139e005eb588a66801f24344308017001e13d446c87cd2c160d641aa8aa30dce1c8c4f9400f802e2364007886102be00840b5816f02d2227c32b834306260b6439188d6868705a444f8343131227ec418825f13d2252c4f74343865e0d54ac888f111d508d61b5961e80432184010859b11b1057e430802111b2166c430800f02be2362010c00f079626c41a380211346096c00e897c804323641e5800f13620d1c189801702d250bc010889f134d008646c8017001e0f2c4d88313068e20c41ba855b285e096c11a801d299e25aa007c343002e236438783cb001e008408185930d7a0a54aaf8963135a244a1a1c8d906861bc42d2939f0b4116962d288768b43)) (q (ReplayFast.packedGroup 6 0x27762bf910e93a30d6c8c3499984020d341b794e52a5e57bc31d8249129e03f4ab1826f0a4a5c624c7d441069209b417393f32c9a23643e3895b8f6a594a497c0bf0445246e2a8880e922f0d1c0be94e292131594916866d013e082c15d8c472a4121bea97886e8f7f55ac16896c704f118e62039630866f0cdca4f450f8fa64f6cab694be8a1b0d9463043cd8d924eb49e043878cd211ac9e7422d8a96507a0ffc3cd16b218e41c381ff0a86055c9fc8ac315fa245c1ab8b1704be246a0ffc639079a2d641c383730ed208b4287850d0a0a2e9c19887bf158624240ff8afc921318e41e689eb16b11efe0ab83868f2300342524639975208b42ac8b8888cb0d1c0be826d0c710f360ac8387845a2e842a88b88845b0f345d0822d0a8605645ac93f915fa256c1e68ba102b22d641c38ba902ae24bc5614387879a2e8448483cd174205645ac832f070e2e8cb25865b17110e1e11683cd17424fdc57e815916b20cbc1ac8543070e2e9443b881b29b2592c3d48b7b0cb2122c3be869f0d7a30821c3d409165e26ec29c8b94845b0f345d08909174e1d841e68ba1025a14fc19e838716b2119457e879117521da41b981ff925e2e8c12c8b17131e2e94b3e8b2f105a464c5a2826700460d5440b8819045a5dfc40687d30c92190c04c81ff2bb61efc01880b0931f24bc5d18259162e08041b9853f0abe23745a287970f320d5438389bb2efe1ee459780a52ab524be49f8b1706ae245e3e68b948f23119457e83cd17422e2448b879110ee2cbc58b8819068e24ba3c8c33d0cd2592a232c3cd174211945d4895b127e27a2232c9c317290e1e1e6838681d303a43c843cd879a503c1e68ba71712263c5ac833108ca2e8c4e7949f15fa09645bd834d29f62c5a232cba70a62263c5ac8b8908ca2dec669886b22fe241c35e89dd162e0d5c12a8ae110e6207c4e88afd079a5e444cc8b2e88cb277458b89d115fa2e9c4c78b5906622e242328ba9079a02fc4f6846708de112c5b583a10e162e544a38ba493db274457e898f16b20d5c5d385310ade21cc12a881f04462b84bc8817d165d277623294c9175127464c789dc88cb11945d349b1af46334a232c465131f05541e64947a7864764463479180ee047a1e6cac3079a251c5d396cd16f6263c5d4837301964e7c5ca89b11746536c43587d32cee2cbcaf28791137b17ac3b3949b2f8a5314136964e9363251c5d383cd131e2ea45ca80cb273e17acb668b7b2f3a2b0c612866d171216a46698b2f2d6621aa4c7c3cd128e2e9cb668b7b069e1d9cbce89b117462e24a6d886922fa4fd458b8201107a196c4f69671131e2d645a280cd057a239a4d8c3cd128e2e9cb66834f184a26c458b820106de0c648d885a50b92011c94386b30c7609224d8c947174e0f34b668b7b13620d7c4a38ba7079a2e54bce8ac30ade21a4435917d0fa61e2cb3b8b2f298a2e9437b8b45071e2d64bab8255014a56045704947879a5e7456189471752032c4e88b17040253245c48ba322f221ac3e994bf014a26f45978347286a1e424e8c9f116b2274412c8ba293a327c45ac89f308ce2e242378b6b04aa274435449f386ae2b0c19e979d2f4d27c61e68341128e2ea456189bd2bd62cbc1788ba52c162e524f7c46b0cd25d824f6c4730cb65d824a3c94708cb2d6423289e3a46223924a3c3cd2f3a0d041b2837d137a2cbc178838f128e2e921e6c3cd1752278c5ac8afd13d7256ca6489e984a22c5a1e6c9e316b22bf45618359079a53645bd43cd93c62d6457e83cd12b7097c5d143cd93c62d641ac8afd079a2e9cbce878106962cbc4ad917d0f1a19644f484670d4927a62b78873103e5ada4f1cafd079a2e9cbcd8afd2f3a2b0c5bd94610fa649424eec25116b10f36561979d02720f324e8c62915c104e643587d322fe04e24e7c4732f9d26f656196b1172926c62358b8893230bbcad5495b902e5ada4a3d449168904e609c948c925f4fdc8de8ba6923724fc5d1490982ae2b0a232c553079b231c5ca438782b22e821c2c5f107990e0623283810262256a1c1c551293d0e06484892f08ca246c299812d137a0e1c1c1838520c20e047408e6307ce140c37384fa9213246c2a88908925f251c49749518b8e0e924a3c91b0aa611942998387070a1d8c0969060879b47c41e68075057524a638987090b05245610387bc921f127caa548f984d25bba46dc66d132121762b185cf02a502d605a80bb004912c62e0943688cb236c232891b10ba055447c85310961217642e89288963154c4a8446591b626f423284b1121e503c545490f922a14b4487491d8ce2247248ac8db08ca12c442e8155143a25442a88a5a90bb503c46d480f86aa083a258c91b122a251c42e84b110a223049e18305101e15440aa8a02928f055450b4915923624544a3855114ad245648d89b1128e1544526446588ca273c4d68914939f236ca078aab137a2a3c0aa8a21128e154452f49c18942045407e921692b726f40ae49478a620cc44a3446588ca243a499c531126620824a8c56d10e6207c1c3838512a24184185830506ed2546186830706ed0e061c08387070a393c7269060928f0e1c1c2820f06160c34830485d82aa2822277c6752d7d1196232891a898b0d442a5885d0ebe52e4a1b446588ca155c25d89bd07020e0c29684c509de38fc71c84fb07ea) (q (ReplayFast.packedGroup 6 0x27e43da9065054101ce16580b3017200fc86d80cd029e05244e087b5004a039403986f1044e220c07382f706b24f8c32c86a5080a1a8217bca71070d0b2e01f90db069a0b2c17b81470a2e14540a483c314922d5c5b08a6716490f0e5cf8b3901f20f0a227d26f07fb2ee459a87a717350bde1a691b105ed0f0e5de8b9f13262ce217bc107059700fc86d834d0596051c28b8515029227042788a8f05c31bc407242cb81fa03fc01f90db069a05242b1814f0f6a039437884f10a4a127c165859f14e50b2e86d80e50de203fc0348073044e220c07382cb0b16183c1d685f70822196423393e32ec229c2165c34d2b020bf443e956b10665d1c227422784da0b82073d0db01ca220c33086f706ba495c9f140e581ca2d8c5de8bbb173e1b24bd040e593f25d2c586403fad9a0f0c16580e72c1202fc1fe803f01ca54fc50d92010b2e162c3898a6281cb02fc07382cb0ac613643868152807f02fc073960905960f0c1fe953f1436158c2a4834d077a13dc11380e514ba137c90c803f0096297c4ca867b05ee28cc8fc42f7879e3dec7db90af1e7242248b281c725c9089e27b83bd2a7e58242b180bf0a920d340a9831d14b6089c26e870914be160c30985c903020bda1fec56714da140c1f683e708950f0e16580e72c12158ca9f80bf0a920d34a2080fd14ba269c0a991eb063a0d4c9ad87c707860efc1fe95d914ee0eac2c1957514bd0ff64c485671106140c7db94c727c642bc4c1823716150b2e07382cb2c1254fc05f898907fa28940728a5d009624ba512c56302a60d4ca6386f114b213c21feca2517790b2e16580e72c12158ca9f80bf0a920d34a2080fd14ba269c0a9831d26b60ff43e34a358ace140a165c0e72c122a4c150953f01de26244418a2706b24f8ca66865910d221cc8be881f146a19a4165814b23e62a56b5b8b088597158c0a98a4906de125c58482cb163d2a4e073953f017e158c07e944114ba054c18e94fe91072d8c5de8bbb173e220c5a749898a6214b45ce444f8d0a1a82150cb6316c22d7c59d89891649039ea9f82a101ce041a150c14f089e5b34150444faa7e03f454a42a1aa7e03f42b394410ac605244d3814f017e15241a6892f00020a840be818b05160a5c53e8a931f1208d42cf80691532113c4198a9709da46ec2f2955d082a5774572846715d62b4432b85989533140c9b7957509d12a5eaa3852309e21bc42f295dd152d113e24f890f09d21bc454b95dd07fe113a54bc65715ae27e46328c631862220c62e444f880a112a1fec21f054205f414b8a9709ee13a4acb852300fa11341fe844e952f024c03e9425037617a43aa4a95a88254fc05f8a80952754fc05f834d03160a2cab5892909da13c427b9576952301f49d98410951f269c0c48222951b1b2425a4a8b81fe2a061a6807515012a264d38a390312024c0284a85869a510cb8b4a83869a0a4410f4a818b3e29fe10f8a7d800256d253bc31d286929d6b15886c93eb50ec43f89f521e129cea74832694e30d7c6564759abb20ef43ac86e10b060814af7475983120d3415583212bdd149e08d85cf0b3e028a213d5d91382046c52b811d069a03fc3e3859f0146149c2138287064e52ec3ac97b10eb91d6697a87590c26481a52bc0b314ad187e08e8a6c85ef0bdc3ae46138c26187c2c14a6d85f2437a4d3c36f134d29ae24f84ea94cf03e44c94a6584f255aa073c201029e54fc05f834d01ce0804a9f834d135d29662508a5881cf039c4208326820f286cb63810694c71bb43ab87532d5e0bda530c6cb07f5297ea2c932094bb046c0a485cf0b3e4d6a52dc56311e213ac52cd2192ae9295e05c85ce949f0d348d84a4b89e2292c2754a39840228e2526c4a10ac623c42788a4b89ee47f49cd91c6949329142784a3b8ac6036451d87b4948f00fc3af4107a65e041a522c6f113f1290e00d8a3b89424eaa51cc34d2b3d28d651a8d031a22349251ac3592f224edc6744a0f8166283a519c201043d0e2e9f39425071528c623a922e945b19d48fd4a2b970211e45d94a2797362e7c5ce8b2d13122d0a0b3c46b02ce4f32512cb9f169e272c59c4387961a2d8c5a9838716a919862a990db16162d2459f866108f21f02048c09120b90afe15f91f494471bc4a164a21a012048479c4a1f8c76091250ec37905de4e3250dc0150012041a047c2d30ce2023a50cc1211fd5169610089af01ce169250bc01b01ce4de250ac7c729d2080c2d2483f8cb620fa509c63b0d491cf6366873c81d303a4121499b869e3094b5e86d713351aceb5e82d2863346ac18c85c9069e46c40238201129e0dbc91a85a529961acc31d93210b052846a07815c941f02e40124a0dad7a1c1e065939f0e0e1ee2505c0f9024d282636680f929bd1ad635a80eb09492816172817d04da2814a7a4a0785ca05f41368f9d140b06549f895b1040603f401249f78d9a03e4b6e484ba38609e215ac5b513ee4bb20cdc19b0569001e003884a940717fc39e49fd8ed648724fdc34d017e54fc19393a1044d27de401881093e719f49cf4791868e08921c0c7910755066e1c0819a90230e04408484b8702212a41bc381106d001e1c080068f3f0e043cf49f184061ef24f6c3412d4d1dee29b86cf0ef5253e1b7834704025394841952f129202f431d9563129d27ae2a0848709f219524f4c57f1e71) (ReplayFast.packedGroup 6 0x2716afc92f28d7342a40e58f308a4b149435c8326932b14c42978cce9327127c35c956b0b0524a649496e32ad5242e0aa803e910723e459247af84d25a1213fc0f90ad609fc3d7887290fb11e42cc47858f0a231a3c8c40d008610523acc561284d1c7e28b94f28e331b8430c875c8d9f0d541ab8b0a8cd72e142358b928cc335e46bb93b71a45187e07b8d688b4b19b43ec459b935a303a293c473166514661a7851723c513162e2862c88eb1bb43a9444f8b5a51d2213c047250d01869378060875b0eb45cf406180c22e6a1d6cacd16725ac45de414f86620cbc565403f807e5c4a09fd4a5158203d45964107820e11cc2358b7e820f2e3423c8b7680fb1da4100859a80e73be40e59092809701f454881bb0b160eb201fc5a500e6012c01f85610ed2159c15d814f084e4e7c2278503099e11d406581070cda0284ac087d90a520bf40c5955b027e065223ac5610a9202fc2448a5f08960e843ec444f807e01cc025814f273e109c4cc81c105761a1c1a6820d019642bc33687d90b56062c94890892a2e01d479c912d24da1d948a1869d22b9053e2d2803f281e1ba40a1926f029d050e5dc8b9b14ce2cd2039c03f08ea01cc083c5610ed24e7c06584cf028501ce2d28567007e012c15d807308ea140c1b9834d0a32152c262875f020e149c227950a8a4f00fc3af854b0ace124c1b98769069a02849b6861f2a2e10442f185268c3f28543af45198ace00fc2d28073092648f49cf80cb0a32270417c86e921da43649378a2a8a331c7c1b98769069a09e4be283210f2109e638c87690cd609e4ab587d888eb012c01f8519027a16949cf8723207a29b480489c1141e0484a8b8f38820f11d4083452790fa5f1228cc03f0b4a4e7c38f872306e61da40658a6d2f8a541c86f404b807e16941a6811514ae046c28c82250446012c2cf4519823a295c08a86610a32052429387590d9e187a3acc1892b0253aa367c4db273d19ae2c5858f0b1a09e49214661869a295c0a346138bbe16fc47f451b8a36299495845a5935a00fa28dc5970b3a4ac223ac373069a1692050c63d0141113e38f882f10fa55aa039d39f0e3248f41b9876900e608044fd442786e615841a695890e465824503811d045308a41134387824240d20a7d23d05f243b20a5c14b19ea35143678d3882974a7467b86c919e501ce1b9876901964e7c91e8719293608144fd403fa81e00fa028cb3b2ce22d5201fc0510786052c1ac855300a201cc01f814f173a2e0c5b98a3110e6207c150414f829600fc6b382e0829701442a9803f1ace2d4c0398b5108ea15bc435917f029501460398051007e053c5b18bbd170a2dd423a857110e6207c1658a51169d053e0a7803f00e62a142b3848f1ace0b845ce8b8316e60e4c23a910685c3278ca66414f80e600fc542856716ae2d445a9839308ea053a165c2e71389053e247910681470d34193956b04021a12039c03f1ace053cb0482cb029e5824028803f1ace154c039856d0de221ac439917f103e028c0a583592e360a86bc88b3682972d5c5b093fd1649028e27b80a3029613dc0518a5711e2158c1a68427028e145c28c84e70eb2149a051c8f10ac60d340a984ed287e039c18e83bf141e051c05187c6829f014427b834d0542053c38b945d023a23c428b930100ea283c0a38a4f020d053e15083c300a213dc01f8d6700e61bc44788563069a053c0a484ed01ce13ac03a8525093e283c13c8147064e080408342a180a200fc6b382a10de21c5c03982cb96c62ef45a7833106aa083c160c55117250a8602889c10ac613dc1a6814f029213b407384eb00ea1494507814701fe167c5418327051e1d5a039d4c713f20d7459d405180a200fc0394167a4de459a073c517239901ce6b3960900e503965b18bbd177653045cf40739106154c2b68873103e01cc5af80dd977229445a54073a8922cec4728b4c80c32ee43678b3480a3159c028850301ce00fc2b380510a0605242b1807300ea0d344e08a85141e443c7bd8061001603fc54480dc80c3359c2b385030292015403a87b50b3e123c8fe80e529ea450c4c194a680a3014403080e78dd20f0c227916680c30524039856300ea27045078061151e5a3a030c07300ea00fc6b389c1141e01440a4814f0ac60d343da80e50de213ac54595ca80a301cc1e7803f1ace0d3426b83e707ea0fcc1f680510dd20f0c16585530ada21a4439917d103e039c100816707fa49bc335867f22a6445c8b78f49058216c40178061216d059e1e186e9144e0be433f8bb90f4e2cd2073c167152a0d649e697911655014603980751382283c0a7807307ea0f9c073818901fe0142073c03f1ace270403983ed07e613642b18075069a269c2cf82a1028e146ca7a888301ce059cbc4869f0cb24f8a150c9c1150201ce039803f069a0a84170407380e628d2165c2cb13f22d845af8a6116490b2e5b18bbd1776242c59c4073859601cc01f82e1a1b61ba41e18a6d22ce047493784ed148a2d7a165c073007e0d34150c2a1017200fc86d8a5709da27043da82e08543436c2b18149138213a427685170de2051c07f87b501c901ce01f82cb0172295c039813d21b60f0c2a9856d10e6207c2b182a109e212843da816706b22a549f1866905ef2e445958a67170d059e2a98b5716a62d540b38b0c85430f0c37884cf01ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ef4b798acc82cf2c7458f94231611012e5dd8bbd167259f45664017807e012c0aa979d06820d941be856702ea2a541c784f70ac608bc0b382330ece507c61295e50a2e0a6c14486db1066005c1bf93e3298e19643788a0f0d42140c2f384e6802f2c845cf8acd169e2bac07b8016846700fc02581552f3a0d942b38175152a0e3c27b822f02ce5cb4b99837906fe4f8c32c86a10466101435242338cb242bc4fd8233266210241e48b1308a2450a1bfc35d15390de6281809313f508be286803e82eb159c0b3803f00960d042b1836502aa0df4082813f02ea08bcb668c250a32293c9ba83790a060dfcb46811d2c124acc274939b0d410dfe2b3803f00960d040aa810502ea04fc0b3822f2d9a293c612937506f25e74b93848f15210de61a0836506fa05541bc82fb2c121a1453943798d0a5ad2117c3ad0dd22a5c1fe4175807e012c1a0836506fa05542b182f52d4e006c27b81750c4a18643a387510c1a264a0bac03f0682012cb53837d02ce159c0ba96cd283e309451585170d52146c3a784e7077a123a0bac167027e5e741d68fdb02ea08bc11993e284f32eec5668bbd173e0cf44a341bb8cd22caa0bacb1f162a299c5844167807e012c0ba856706ce05542b0922d14ba0d04af586e7247a0bec0c582232bca059c3cb972d0372140c26d861b05764cc452d41b9a15e07148444175807e012c2b0922d14ba0604111861d152a48f41a095eb02aa2964425969d04f105b65c78b8716822afc47c8b2a82cf158491e895e809705b4b6685670926242c0b392c10f32012cb0481492b82158c538404ba582565ca0e95190372140c0048077009505b60b3890b007e1e640dd836102ea05b41bf960882eb0b8c0ba41bb807e242c3cc898902ce50941c581bb15325c3c2f483790cfe2c745dd8b8f08e616621bcc16712160de401f4799807e0d04b53803f02ce242ca0e81b9002600241b2885c86f30de427bd41d14610dfe08e8f8882db1ba40a1926f21d9059e485803f09ee059cb66837f06ce05b21bfc87d154a041c2b38493154242a48a1840b039a45220b6c561247a297c3cc4167807e0d04ad2898909ee242c01f816726620dfc1c78a5f283605b435ccb0b15462c721bfc4f7007e05d60aa8a2482cf13dc01f890b130a059c54f8989154205d420286b912820e3c52f941b153211cc589837f172525063748143144a49bca9f894113c105d601f890b09ee26141bc8a9f079e573c4138a9b071e296c1488189052e297c10181750b9e04840eb904095371ba40a1926f03ae45ba0b3c989121600fc0b389fb071e4cc452f941b22ca05b454d8a990cb62c4a552c5670c6a024c281974295475124590498595ce2ba456f960b02aa2aba27bc03f0682159c27b96cd0926041c1b2815506fa31844c28959827e400a27bc03f0dce1a041a096a7121613dc998816d16362c2c5898b21163e0d74239865b12b113de01f86e7121621f454f84f713f52a862b38493020e1ae254fc567012625d424a86b890fb2a7cb668ae515a22b6c575852f10f928c6b0495df14612086599882117692a7e5728ad115d6195c92e8598953b0d7c5854a9b9642095c5db437f8cba0dfa54ccb49176e51245d941759fb6404c76281751ea92896082813f1531242e01f890b152a28942b38105027e2a64b668493020e400a54cc6e902862a5e9379014952b0d04afa416782861ba40b34a918a0604145484a25944a00fa4b5cab5159625ac5604a93af1a2cda47fc5df11fd2a4609f8ffa951f075c0e590b295170d8c100960905f62a264a4950e950b075c0e8908e83b30764a714a8391ce0d8c1008a6105f5087e10095f9043d2716177820106825b8cb5c8224843f08044e2821e94bb19b452e4a8183764f9c2f486a094331a5c8a64525943240a213cc34106ca006c2b1968d0f2e0704b7182792ad65a9452e96310c3a149253bc3a30821296eaee8a5b104d29ce1a0968f0d425a0c9454a0f8ece309435095e50db60a24307883289db283c27645d1a2a240dc7bb9149215241f49bf85d1046651e2538c51909e129b62a893d694cb18742c14a639fde048481543bb8bc20eea530c9490682352a52fc3410d021da41b3837d04960bec102950e94bb0d9c3754a5986ce19b452c86ea94b70de410d4a5983821492425c03d1095295e09e93c684971a04a4d824a949f511c3bf4a4b83622684193442784020d0421342dd84820b72524c5331339291662e94491859135628a84d48b3f0c84076859e946b1584ac44a33882a103c2e191d694635824acc885c941f127c3944961820a035a49aca1b26091aee24f86ba9253283c09e8117822e24d235dc71d0d7513160fa84c503d9212e0f2928a8a4b06040f8401986820804b5387f106c614942b196990e26212c00c923b084f475421382209097158c1b1896912c2054a00cc149003213a2389c34104021fc41b185250ac61b9c425814914961c4ca9891c1125208840068192944b0d042d3401b80360034b63885c8a37252435086850a36163449449938682158c1b28993144a13aa515c7430efd289e0219778944b4d24273484bac12212a10fcf5f043d00669cd8018942b163c2cb8630940f251414949fb9e72072c857484b86c60d0494989691096470c8e0926b0b21212e1b182012c6e4a4c00a884a93c73fec79281212061) (ReplayFast.packedGroup 6 0x154c2b7886b0fa6280453e4a3f85d65a9c18a8a3e94fb005c55887d3002e14bc9bd838f15dd20c664c8c091062360a539c331293d29c62e397a894db19ccb2145a78cb6169a52fd77316c129761b492788f2b2bc43ca8b3a92ab19cc4aa4a55836a091a524c2090489268e34b89a3286d28b65168d3693970d441b4826d24d6152c0d9882e8b4f03343d74509960a2bc457789cb15f512d607b8a49026a14243ea885114b612d22cdd4c5068a031c2d38be3020a166c52a8bc68ad751843ea87d310a221ac2b54a55831e29522b5c56b0a125ea435e8b9f01ee537a13fcab5156e2b04557833304d205c413f4a5582e23d3a0b6c6f113cd00fe01f816d14aa14cc0aa8abc94b71af4bd44a59a6f631ca526c84b170a2af42a9856d10d61f4c526462f8de204743174a55807e05b40aa8b770aa215b4527c86b0fa6212c55e8a4d806a2de2525c551148f0cec4a3427985de07d20b6ca4704f211ac0b6803f172220c40aa8abe948f09e4518c46b002e2be2515c6c915f522e65da940d160109e600b816d04f22c7c57688670aa22c4a13cc16d04f200fc37380171172289e5de8b070582219a45cc0170a5e154c1af88b90cd22be44338b90944b15c443587d31401283e5828afb104a2ac2502caf110ce2d32500d46110ce2b2a230cbbd281a2c1a13cc27902aa00fa13cc017007e158c5008279245a48f432c81c108c127be5818bb910622b22230c571215e21a44f7883d0aa2106c11884609403158c01f8365002e15c4434883d04f248b43cb865909b60aec06687af13dd09e62b8801702da27bc434917d0aa24f3413c49ef90d61f4c43849e190d2196441e87ae939f210c68249c58a4a3c124bdc5ef2ab1255630786a682db25540b6803f113711ac2978155002e19ac44d887092ab00fc0aa801702da14bc2b085530ade21ac3e9895507170e2c55949558a5e154c2b7886b0fa621a48be8017279a21c655f946115f11586566897b160d10de56680ad160d0a2632d8b1a849715444ca416d807e507c2a5856106ce1e5c91685eb247a1b9c125846b020e1d7c0b6424b807e159c00b83670036507c2a580c70ac21e5c91685eb247a0d143b3824b0cda1d7cb7197a9064e21c4a8982bb09b63dec8b18437221d092e2b083670f2e48b491e86e7068a1d9c12584930c7e450cbd4914d064e136c9ba828929762954513895493630cb41988c8e933b0d34502499b8a5e27ba4c5c2f3131526562978cd2815f00a405747af88d629b22cac3350f5d0a7614e8a7c811f165404744b98aa2273a1b0c361097122de1ae88b684cb17ac1324993869e46c24c2d4c5133525ae00b81fe92bf0fac9b1406980d24bca4a0c201274d24861b489208b1316ec2c444538ab2114a2d8c5b1140123ae19788ea916f044445b487d86ae0d64590484b802e2bda3e0c5310e251d7e46d875e8f2b0cb4107475f869616a43bf472386620cbc5ff47138662083a01fc03f002e305a327c32f2c9519161ab835919a10de6299832f041d02ae195820e807f00fc23580ab002e0de2055c22f007d02a632496d6800f52fca4680ab015219143278006872f005c3894395872e0e5400347138ebe2d4a1fec25107f91466b8385190e26154c2b7886b0fa61c8c5e5886717d91c8e41287231a5114666978d4717e234ec64385530a311c4e5f988251a79166e2cd80f917c51466297871289cf027ca7a403f8a321e54273803f199e265466385510ade21ac439917f103e29446588cc92982299c66682cb194900fe28c879509ce00fc1ab895f04a2323a28cc79509ce00fc28c87c1109631a466b8cd50aa6219a425c52f0aa2334c439881f10960cc443396a118dd212e6728c6d06b20cb445947c18a5e1f0443e89410ade20ce2a98b928a3300fc273879510662c4c297855119a621a4439883d103e14644b48867109525a66368cbb065a5642419c03f09ce1e541ab883310fa257e19888b2928321ac8bf890ba81a2be243ec251192d20ceb7f883290972944633483386ae14bc2a889b0904329445a447c18a5e27bc1288b068f330cb4b504795a81e5c4a3afcb6110ce2bca391d6e728c257ec64245198ac65624b0486590a31139eb89803f09cd1c4e056899c8cff0d2caf1462581ee33ca28dc7c1279914660668a6c89cf2d545798b530aa2503cb7c448f8aa61e52228cb8d162619745c9440996822ddcb9a8b8e87fb2c145288af08717518457643799626094457c422f96a611ac5aa41438aa2219a05bc7c70ebd012e01e8a46803307bc82781f4802f00fc00b83410402050cb6680192d4e0e3ca7e8a248033050cb66803f002e0d8c100822f0eb216848ea80bd016e29842b185cf10ba269c025834106c60df400c8749149908be01f801706f208bc54a8a82845f00fc00b814306f25b341174143807e005c1a0836306fa050c4f6968d07fa2a2a0a1c017007e0d8c1008a61007e005c1a0836306fa0e2c1fe81d88097050c02541d985f60d040ec89688717005c01f838b07fb0554213438b802e00fc1a0969906c60804af3963686ff0d041b1837d0f2e271403e437986825a6438942f78402292a0a1d79d028604fca24926f169a557c55b42dd969a46f455b42338ac2562439182dc845f0d044c4814305ee15442b6886b22fe20842398155131215b443587d3027e25ac8de8a9282eb)) (q (ReplayFast.packedGroup 6 0x2c342478b54885f4a3459d8b55091e2c3417bc20106d60d348d8894901660bdc193824301b62682183c4fd14dd063eb898051831e0554297803f159a07fc44c886b0fa651840288b0682eb12cc183948680a32b3444c886b0fa64dec59c884f10d220141b28c61177601446128b9f0d7a57c2028c341159a2ef40ba91bd0a1e05f459082e315d601445a7418f82aa063a204c70127f50766235890b1349063e20481d90aa614bc2b6886b0fa6063c2358870831f12c40ec852f0aa615b4435803f085e14bc2a9856d10d245f49dd8ab7156221b43d483450ace5a34557838f2d4e2ad40c78ac902e2422437a907d0a02101c39d81d71dc110be3e9946115f6213c3e9852f093203dc09a9453085e12ca204c1d90aa614bc2b6886b22fe102425b89cf156112de3e9843528c22c12204c4b10a5e154c2b6886922fa4eec0ec852f0ada21ac3e98a05144a219c55887b316090766258852f03b2102423c8ac7113221a4435917d0fa64eec9bd8b49071e2cca204c4b103b2154c297856910d245f49dd883d10d610245a484a9168110262a9852f0ad221a441e917d10d60e3c2048cfb158e12a455f4409966612a45954337896e2b1c565833715690b762cc8b1e83b30d0401f856703b2119c23582dd0a363094ad286a90e9a102216ec1d90aa614bc2b6886b08d62afc21a89a483b312c41a08365007e159c16e95a50a3612f41008985084e57cc0ec451b93da0e3c28cc4fd096b041409f900885bb12c42a9852f0ad221a48be93bb10d60d041b284b505ba12f62a9852f0ad221a48be93bb0aa62c2c55b95b719f62d2c6308b22896b12d410083411292109c15e95a4896f33ec8de8b36896b27b42a984b10a5e15a4435886922fa45fc1a084b505c612dc2878ab32b6e2b2225bcb1f2b6e2ee225ac55302ce56dc5648cfb166912c601f81fe89531d8c20d865b236e4f8422e84bd06161f22253cd3f0dea345a247c52f08d6146a186cc93281a35f2028c1110df2279a025c75b05b60b64313860d2ab100fe01f804b286212a402884b48097123ca078051002e12a44d8804b1ace129a025c4a9091e0c34028803f2c1212c402584b5970a12d4196884a896b436c32344b1802e12a4028923d13622e146b3864689530c340288b52894f2cfc48d8b76891f5c4c186c15500a20c340838a4f0ae110e68ec84c0886f21ac3e98397957a0e0e9bd8b28861b00fc0aa875900a25cdc526427fa6f600d467c423397fa4dec67e40b794b22f32028c051016e0c3408340b780a200fca1880b6830f5bfc57c8b0107062c1205bc03f00a20e5c13f8375091e129c05b8187009658220c3c32d1166097c1aa8b48816f129c247803f00a20e5c00b827f06ea10e406c80db009614bc57c8af116022c0c2a8899506aa21ac436820f10721ea421b89a3114e02da025c14906a2152c3b4836f146a08cc33b823f048228ec7ce89fd00960bfc3dc84b1030d10e6b0482bb021a005c2978af915e22c045818551083626541aa886910d621b410788390f9e1ea41838305024e268c3f9843909522bea253c567280609fa247c567072e005c249895d229909fe247940f091e005c0aa827e891f159c02883970926005c063848f019a3ddc25a80ad157e129c55c44b595f22bcc253c57113c22192247c3970ace124c02882bb273e136c8a14187830e07c21cbc051061b1d6401f41439772050c5c7427f917a297a028c27f0cd6014413f8a31065a14bc323427f84fe014400b852f072e0c342478b07169e0cb41aa88b2891f154c2b78873103e5adc3cc85192b0e2bba186c27f007e01441cb854b0ece005c2b1836f0a5e582439280d9086e1b4c5c985510836083cbb3830b061a2bac83081a7092e272c2944437865a0cac5774397802e5bfc29786d3144d09febcc8051872e041c1cb827f02aa14bc5b18b5d0aa615bc434917d107a0144b0485a716a90e5e1cb889b045d0e5e297803f094e09fc21b8155072e50dcac386bd1402123c435856f0aa2154c516448f8ffe2cec5ab96d516490e5e0aa8b6302aa154c1cb443784fe055421b8b6286670ccc13480f92d2910de29784a704fe05545af848f167509fe2538017007e0dbc2978567096e158425a827f0aa610dc0ae856b0b3509fe2b3815d0a5e15bc43587d328c21fc4064827e896b005c2978831191210dc5e784b5193d20c600b852f0aa615bc43587d315e614bc3f888668ac3005c25388310ac214bc2a9856f10d61f4ca3089ee9413123c5e049ef9592123c55b48318ac214bc28ccaf1091e2c0a25bc017094e14bc28c84b713de21ac418856e93df1f4c8bf9461139f503456544b7807e12dc00b8b070fe2005c29785530ade21ac3e9886794fa2ac225bc017096e20c62a88553106112de297856f10d61f4c25b886728c230445f4848f182512de2b0852f15e2123c4f744a7894e05544e7940f096d272e0508a4908511c961a8960901b6036408e856306de270413689cb016e1f1c11389a724d6011c39285a90555280600b8af2939f15442a98d36896f05541cb44a78ace0574500838f094e15442a989cf1811129e2b3815d068a5a341c78a3f0a5e15bc541886b0fa61ffc4279461156a2abc5648ac1027e506450484a7096d2a0e297856f10d61f4c2b3815d071e005c558852f14fb4dec5774a018ace057400b85610a5e) (q (ReplayFast.packedGroup 6 0x9b4ab581ae833b5e64003418990de027c1058175aa420aea0b3c0e9057504d608889d0824b0d040c482e31f19038e1a0818905c6465a003c007007e038c0ff81250a5e153c2b6886b0fa6123a071c0e3000e01443b4852f067e12c42a7856d10d221ac42a87d3109e059ca078865273e1bc40b681352966043408882bb09ce2ada0b6cac128c22bea0b3c1550a5e12c42a7856d10d645fc0ec8a25141d038e003803f01c60554092c1ff281e14bc2a7856d10d645fc52f40e3800e14bc01f81ff018e153c2b6886910d61f4c427886728c2041409f8ac11bf23d546fb8499290e12ca067c1d12111001e028852f007e08a40b38007019e07fc59d854f022215b4434886b10da21cc4028855109e45fc3e7816d16ba05d45af940f16c21924a0b877306020c0c18286bd01c625fc56b812903960aca071c76110aa04442a788f50a5e03bc0928b57093221e4a5986c309661fcc071805b0e06107420f839482eb044437c919916ad05b6297854f0ada21a44028b3b02222664a078b0d03822d84117817516be55949cf816d15ad05d6bcf8b56819f08a40b39713000f05540288367000e0804544963a800f00fc028800706ce033c43289bd273d033e01f8051000e14bc0ff854f0ada21b43d487cf10d645fc4348805068e033c08895f5273e067437882b9025205d40e782f12f6243920cecae915ca26cc55740cf956e2d344d98b48800f159429781ff0a9e15b443687a90f9e21ac8bf87d310d22154402883d06ce0d1c63094c92bd648b4afa939f0cb217ac37892a70e5a309435580cf02220ae409484c90996058c02c849b0bc205d45748007155d05d60cc81cf0e762c72067cab7169a23bc5858b4b16822b54aed873b0f5e03c42fd80cf000d059e114852f007e059c0ff854f0ada21b43e78b3b164a04445058b5682cf08a40b381550962153c1a08051299215940838175141a0dfcb5441758a5e15b419b886a82cf055401f8051045207fc1a0856702ce4e7c082813f201213f43a0877e82cf14bc2a7856d10d645fc3e98869100a15940b3819d02ea515c3d197c915662adc55786f12b29067659b8b3313662ad20b3c52f068215940e0854f0ada21b43d487cf10d645fc3e9886910aa201441e86872bd648b49cf86590de2059c3d187470e9242bc8ae81cd20d61ebc56e41678a9e05d417d816716462cdc59a8ab50386044415c94132aa61cec0798129099601640ce86c728cd08a6028803f05ba08a40ff8b5705ee08bcbcf846084530b74b8941af84da0db417281ae831305f43b4834729ea080c1b6826d2ad6062c0c4867d0f7a542c11482ba835f41cc2d48721035e486a16ec38f00a200fc16e815503fe2c941858461a9f22d7a185c93305ef503c5b042dd80a2063e01f856729f214620bad457159224cc5654135825a1264afd813501ee05d2089c20714b901460c7811300a200fc17b852f06160b740ff8b4f0a9e15b4107886906060cc440282b7177a561c5dd430b85ba14bc0ff854f041e0cac59c42f7831e044c028852f007e0bdc1858349097a07fc2a7856d10d645fc58384610ece53d410384b704b62baa25ec2f7160e0944590430b807e0144089818f05ee14bc0ff854f0ada21ac43987ff103e0c2c5908b39160e096cbc88aeb0612097c5db842f177627dc5cf430b86ae0944bc88c7885ef14bc1a681ff0a9e15b4435884f05ee2e7c1518aeb04aa09845908999176d0a8e13682e502fa0a8cacd907285ef0bdc185438b94721ed44a0430b83fe14bc2a7856d10e6207c59c887d2f210b761aa8b4e82d30d1c10088412b41044e185805106b2154c1ba852f05ba12c44fc870107161e5429794cd10d645fc4fc86f50de2044c128940d04b605a44908ae72b0e2ba20b4cb1f2b0e2c72089c26d069214bc4fc86f50de22c0c173836b01be486c0898119097a2bb4490926b0f760a949f9965b02d20a7225ec99b15f10e2e29794cd10d61f4c4fc870107162bc4a308ab6871714bca66886b0fa627e437884bd04a251841c5825b12422aba25ec52f299a21cc40f8877156109ae135883685bb0c2c028852f007e0b7425e81ff13f21bd438094c5169512f616e830b00a200fc0ff852f13f21bd43b394c5097a20b458e899d04aa2b9a25ed4c50a5e533443587d313f21bd45cd95fd15910b762a980510a5e00fc25e82dd03fe27e43808b4d14e62d2223cc331293e208216ec051097a0c2c297803f03fe27e437a82e117722ed437e847905b9143e4f880de897b0c2c02883590aa614bc01f81ff13f21c0425e8713169912f60ff852f13f21bd425e850f05c2266458f450f8a5e0d642a9899b0e262e4225ec52f299a21ac1ac85530a1e12f45dc86fd163d143e13687d3068e09543898bb915962ba4173917702fa56f2185c05106ea159c508830a897b14bc170430b80a214bca668873103e0d642a9871305410146028830b16c512de13682e52afa1ef4a69442f85da069c49e800f274e2454b44430b831e10bc01f805103fe350429787630ada21a4435917d22fe297c25b958716be2d5c9ef84990616418420d8b54896f14bc2b6886b22fe297c4278b25286e2d5c35e96d0891f2bcca308ab8885f00fc02881ff1a82063c217848e895328e40078940891f14bc5ae84790ad221a4435917d107a12a45aa442f807e07fc2178b251332) (ReplayFast.packedGroup 6 0x4a62839188800f04a4a078169000e5cdc9cf86f102f612c42a7978f022221a442a919916f105ee003818f167d04a60038b83000e063c01f81ff02522cfc298978f10e6207c5288b52825305540038b8302d205ec094819d86ce3182094c007157a001c0c7817b007e07fc59f81292e4a5e3c435917f230a1af4a4687d32bb603bca5f80a5033a54ac4ae419dae4a5e3c43687a917022dfc56d86f927d504a601f81ff2e4a5e3c435800702d2063c0bd8b3f022221b43e78869100a159419f8367245a19c49cf886f0de20c849ed82ef02520ae40e58ada82f705eca0780b682f700fc0ff854f031e05a4003819d02f6339c67f8cef035f14c4198880e82f707fc2a78b3f022205ec19583551a22083c40b850710aa559c264419d82aa02de0c78169000e00fc05b81ff2ace06ba05bc23302d21594003818f007e092cb9b97c90de207fc2a7978f10d221ac42a87d3044a067405b422597ca08945fc4233800e00fc0ff972504fd06be2a781af19ce2f7c6778533065e203a0d7c90d17ca2fb40888d1128b6469a0bdcd2b1a5e33bc0bd8d28831f05a40c78007056606bc119830705c221cc40f8b5305ba1c6ca1b42dd84f60abc3b4947d06160cda139c10714dd08ce1198d67007e05a40ff978f10d645fc00394f917022e0ca608b7884670acc16e41d980fa09cc1c541af831e503c0b494f9000e00fc0ff8b81170624cc594418f82d2001c01f8233031e2af4183853303fe153c44c886b0fa6076419795fd041e0d5c6b2826104be323413687692b4206ba0ecc86b0fa60c340ec8c81006a34a20ecc30d060e34b4136836d0ed256840ec8cbf04ae30ca183c8db060e4e7a186c769069653d4432939f0c7e0c1e33f867c831f063c0b4424b800e00fc2b384fd020a40241258bdf01f22fe2125c0f501ee33e2119d7132e4a001c01f81ff2f1e21ac119826d05c62af419f93db170508ce0b494f92e4a00fc00381ff2f1e21ac3e982330706092a17dc55306ba1c040e78507298d0b86083857085bb001c5a942b389620554bce8007071e09fa0b4d0db02d1073e9dd8111081105a60b4940f039e001c5c241cf839e001c1708b82853b233442b9198839f05a4003815516a505a6b9b81cf000e00fc0b4829d17f63004bc7835913f221cc37a881f17fa5e44a628bde853b00fc00381cf053a5e3c43587d322ee23cc30f429d9ada154c6b188ed118d05a639181690c8e30020b4c723053a153cbc7886b10e61f4c8bf881f2eae4dec4798d751a025b5cac88d2104da02941078645042e05a4648429d9ada35ac2a987851ac5073eb9b81cf000e0a742868b5284d71d8c1af974b10261bec37f826a853b12c4bc7886b0fa6001c1cb41cf800e12c413f81cf16a65e3c434917d000e0a7460093bb071e2f9214ed78f10d61f4c434917d000e2e1401f856709fa0d2c003829d0dea4f7cadb916906021cacafd82e32b56332214ec0071701073e13f8b53039e30045fe8bff0dea0fec3648bf884f3081c01241cfaf1e21b43d487cf10d645fc3e98869100a45f414e8d731aea576c8c280ef0d7a294c69081110df204a415c873b00fe065c0e785f904f230aa14ed17f0fa64eec14e93df060204dc07782b3071e347a159d1850d7a294c59f429d867e35c43688d1c84ff10dcbc7424b97fe24cc5ef40b784fe02da112c111233106769cf8565068a1d9c1b294f9298a1acc50682052ad65ea49c582d0830f03d4b434175819619b4a64939f06e61da435786b7184a0c9c105951302e903761a095ea8173044438091988167568c50540a987263fc2028c34706d60b9c13693f32cb60a94ab59569053a181c2874007807e0144003819d01ba02a405981ff0a5e5e3c435917f281e22e412f8186816714bca0780b3103220748bf881504965e3c18640b3a73e1bc4a7c94c9281e14bc059978f10d221ac402917f01720acc4b440b994a250341fe8c66816702cc5288c7f04a232da059cca104a2336a054c52f007e02a440e88152f1e07fa054c03f00a2001c0ce80dd05ba503c2b2834d0a5e07fc2a7856d10d220f4054820100fa02e40598167019a2e44a7b87ae81670d3403e82010aca09cc059822481730d3423c8273236202ce05c80b30f7a269a054c54f281e0bec58f852f0a9e15b4435917f10e611e4054830685f7503c3b482fb06ff09645da43058ed21c444ce88d7145225eca8542fb860a11e216ed40f0a5e53249cf94f90de207fc2a7856d10d221cc402881f05f60acc16e8cba85670d5c1598b4c85f7294417d8b0a866f2c6c5848261133a2b42185c30504b22d2206ec19d281e0372183c769103e2c6c182c35704aa0964bc88ae5133a2cca0a1c2e52b9903760ce800700a214bc01f80dd065a07fc2a7856d10d621b4439917f0f52207ca0682512b22050c12f825b169a15945da8b1f15d219d447194390de2036439b84b724dd050e6bf846b0285037606e8007007e07fc582854f16060cc44a38afa85f70cc466f40dd807e159c06e8107060d03762978051000e067425880dd29922c7458f80070a9e0cc4150c947162903762a7856d10e6207c434880506ae0a8406e820f0f820c0c15b8b4c85430d5c12a87690f820a844ce8ae885bb0d54159c111045f46d4ac841d9869e07620d7c373069e09b4ab581af1845059e1b9816684530d544e3959083b3)))) (q (q (ReplayFast.packedGroup 6 0xe147c7950a83171ff4b22418982221be426440a7814e4e7c0c58189033a0cfc06e81552bea4c9c00b856709fa42bc1188fb72d8e5a3c0a4933102060312105cab104a62b1a0c4c0072f3605540ce833f031208bcad282ef04a6093c5724189a73e032c378979b02aa067419f866d041607040c487d92b4a0b7c17785670a06024c117916313f608545738ae910762b7a230cb8f17220db6b058b868417032c336833f0ed209b4171968d06c2027c10542df891255020c4c5eb06e60622117cb0315622becb058b0484170aec105800b2cb907e65da8ac729aa2e620c5c0a7000a062c2b3815d069207e4117801706e6032c9cf949b0bd60814437422fa8fa07e62b3815d045e07e41b682df000d0db62a7817516c22bcc5af833b128e2d5a182c54f1a6634d41828460845f05d44b5973d16aa15442b6886b22fe2d845798b5f0b6e2d5a0fccacf045e153c2b3815d02ea2d845af80070a6254fc2b680ef03f22d5a182c54f1a6634d400385312a7e15b407781f91a6108be4b58ace8317029c0c5856702ba123c18281c102fa0bcc4c581ee8317029c2b2822f000a062c59d422f85ce1c441b6418b800a029c0c594c508f2123c117825716b908be2a7856702ba195c00381110ada54fc117886c891f062ca3e4479814e0f1e4d681fe831753e40e0818b0e161864179818503dd062e38586e10ace0574567818b14ae549a0b2c6f9169d029e053800502ca0f1c235d79b000d0f1e5b18b570a5a0d7c235416582ca0f1c1af973d08d723845aa446199060cec4a38d30878f2d8c0b2c50d02c90ad61278aae82cb05940aa82b5002e0f1a15ac2b503fd108637a870116950f1e1e393cd119645fc5658ac915620cec9e18ac0878f301c602853128925d2c3178be6856b0d7c15a86692f3a4f8a15ac35f056a5e3c2988c06856b21a48be93df180909ae5638acb09822ac20fcd323070505960aa8acc81c33254a248c7c814f0014053816901c205949e688d1102a1544463979b16ad0596bcd8b6281c30384334835f0a664f8a070c551177a1e145cf40a782d200140fc80a72f362d52053cb9308560d7c2a987630a6604b49f1974b0ada198c333886b0fa645fc070896b120a2e4457c833d078e1e14a5f95db0eee194405380f10d5a20dc408849d08424182070c53306be4f8c33386632e961a1c37d8b9101c2154c299856d10d645fc9f18763025a0cf41e3877702ca0ad20fccb9306be14cc22893e281c30d7c3b181f9067214cc096889927c65d2c1e3886910d621cc33187010ca220343e9816504d6038409b441d8aa61e121bcc0f719b10a862a98551181105d6a628174800b0de458482a1000e5b341bc82a1000a10742308007065a5b3457644619642154c43e820f0a5a2c52150c379000a2c7458f833116261544150441d86ea05d4a3e437988c21074595855106ae0de4a078ab488c3107459b83310a620d5c4d48b2a886f14c42998be0883b1074002843706ea51f40ba846b0a5a1182235c35706ea0944b9c88e115f111861288afa88771bd4a634437ad9a001a20fc03d252d1076bcc841d002e07fc2a783570f82001c05f82552b022ba220ec41d06ae094457c85510f811076b7f8357172215444c4820e858311cc5c84005800e0b042a3800526ee2c22002c25900090b0600282c10a620964584825f15da25ac0d7978f161621ac4d580508583001412c8b1e845f1f3c8c7416b806a2e72002c005045e001c1ba856702d653e443e8b1f177a26249f18669172108be00282c10d9e2c7c5a6841d177a26b49cf81ff0de2044420f886910e6201440f822e883f2624bc7441d85f625ac1288b0485bf05f449742c1800e0dd42b3816a800b0014a7c82c1164221f4bd242c1800a53e4298835705822ce40ddc1bb27c50b06a7c8531059607fcbc7886910d645f48bf8251120e1af40288b07279a2be2002c005169200141ba81af12d651f2002c2c1083e00140658b0b04aa094456a82df15e10016003842b2f120b04198873328be0ddc40b8819103a45f48bf8815120e2d3c2a98005118e32d2160c41d05820cc429897d716410b061aa85310e66001c528842b28be24e440b881d22fa205400282c0884f2b343e68b9e85830d5416087c0800b16d429885530f1a5da42b788c70d5a1b5444e880304a2001220fcb23083a0cc4ac88817103a45f440a85312f1e25ac584825118f24f3463a441d935a07fc0d7c54f035d10263e9967887fb0c549b243fbaf0e3c921cbc98d21d902e605c93b12c810e2e2f58582860f244c37741018012040205cc557017105d6183834b01960e2c3388174825308cc90040b3916e0444059412781ea04a409343958bfe2532094c17b02521f2a186c30d0b050c0e18187b0841308248e4438b923a1d7a1b6c36d24364c444bd879a827712644e640fb81f6214c09d438389322a321b1c35912ee4f7a19bd3df109a5a42186c369034e0bb430396c08617186435442df8c4e0bccab282df29cd0b8633e94d0857b1234b4d424b84960f12116c20106c60d043b3822d13263094ad5842714c25ae4b3282bd14390a7637a8557053a56da16ec53d0c9a02b4a3087d708750ace1a785c10f0509fe17f8a5d05f9092e46482338bda47f41234225a1863dac21990d8831f1b2c47541878c32160a0bad39f02ea1cb20bdc18726f5) (ReplayFast.packedGroup 6 0x47c03b95dc831340c4261911882d719cc52a4169ac6e0c8410387df0fcd05360368f5f2c6e4bf40ca40eb8f8e591205bd5dd20ea0d0a057c97522d203ac4c18c7b1a325f3c68d400384f600140b480e3000600fc25d8567015e4c7c0df40af84f600140b480e30006036c06c803f0976159c057815d096e1cac27e81f922d24c544c38f8f130645748b28691169102be0a4800384f600140b4816b016e0d240e1803f09760dbc2b384fd07063edc741814d01d2000c935832701964e7c10a8679047a54b489690af01d6494c21c84930a9202bc4bc40eb8ace0f3c23d97ae815f10ac8968e831f6e04c4929843901d610fc79c80af1ef502dea7784b68007001c13d8005007e12ec0b5816901c6159c27e838306de503c0a68349038608ac19d912d016e12541e78002816f00fc25d856709fa10e405b8304800712ec2b384fd0e5645a42ee8e831f6e119c2b8886910d645f48bf80eb1e72062407280032cbe129a075c549242a56b40a380eb233909ce0719712845312ec2b3822883f312ec2b384fd03f105a60b58273029209ec002803f09760d240df856709fa05a481e41bf86de06fc065416981b2036c3e39009069205a409085492c5e3ce2139c16b007e09ec002827307070dbc25d82bb0676054c28a83490ace13f481e912d098645a43958f5b04da5144123926b03660b240d8882f0f8e5c0a19dd3150876091a139c03f0976159c13d800502d613f413981552882594c3de82fd21bd08a628081f9a07a44b4261916882d705acb8941bfa73e08fc33c886e82d709ec002836f067e0df40b58201151105ae0df803f0a9e5e742b6886b0fa645fc0b541bf807e12ec2b384fd08e609ca0b3c32104da059a0c4c873103e21a44028b5d176608a45a4413795aa4eec57541258356185c0fa40e9864203a201fc1ff070607e401f979b04f6001400b833f02aa53242b38c0d2b56038c1c7833b0936052409b81250a0611bc8a1412583f209ec002838329920cfc0aa803f2f3656ac071838f0936052409b80db002e0cec2b18955037e1aa40928189045e0f244fd4125981a15442b6886b0fa60ffc0924137802e00fc2b38467091204dc281809313f654ccabc449b870607e413d8005299200fc19f8155002e0e3cbcd80e32b560cec1b785672c32046cb1b820710ba118424d8503025210e224dc27b000a00fc1d180172f360cfcad580e3071e1184606833b0aa215b443587d3024b112c052812488c3119c24480930ace140c09b8f3913f6075c90f915c824b1184092446f88de5d7a230d4bf2f022c1219dd79b181a0384419856c845f30341178551024a2b7c3c28ae8845f0384a668c5483f30cec258416b83f209ac11784c102d50cee13d8005070611840aa80e312d6126c19d8bb517322eccb058ac68937126c2b8886b0fa608bc12e81f8826f15c443587d3181a04da24ecc5b18ae12e460c449b95d22b7c4128aae8307036c06c836f03ee060c0fa448f8ada54ec4364473867e1e02230d79b0705060e11d81830fc1062627684e881c70cfc4c840e190d61f4c434917d0cc2038c2968189006a038209bc461026e03dc5228c58826f118409b8339183a3054a248c1e88c32f1c5048bc48877090c8e191c10bda0c920d2d2af034910e67db912d08ae450a10ac0790429107622c845722ca17b4896438384f600142b381ff007e0de6150815c867711cc2308abe85430dbc4e094410f6a594c42e419d8b1e162c3984189980a51245f3412595962b045588a471591038e6bc8c09006a326205bcb912fa62e4a053c34b0f0100160538b09000a067405380e302d202dc53c8b1f02aa107455940e3800e00140ce80a7016e1b9cbcd81ff0a9e05545598b1f0f0a2c5205bc0e3024a05544b58b21163a2accbce8899087621ac18080b6824b049457681ff02aa2acc44c886b0fa600d458a412582aa005c5908aed15665e742a983390ada21ac05bc7d3016d038e003979b054207fc2a781550676038c298978f10d221ac42a884f09362f6c5eb849907060624077812517a5038ebcd8bdd0a662264435886d109e1f3c66c83792be2554c35e80e319750cee0ff8b1b163e2bb4bce84392f1d0a8600b8b1b163e2bb425c8b12833b0a840538005161205540ce833f02ea15949168671273e0dcc19d81ff10de242406e82e3254e2c7c2a7856709fa458c8b38771091e126ebe68b14891f123c5ed433b82aa005c58f833b163a582c58a433b97b62f545e48a4b17ad0a860538005054232ac0b485532f3632a40aa8bd10f0a329a150c1692f36143419d81ff05423394671815517ba14cc44c843b10d60c043e995fb19b10a86298833b03fe14340aa978f10d60a84559977505c61ae2150c5312f1e21ac8bf87d30542576c8c280ef0d7a294c35c433baf3614340aa8b1f002e1074150c2a117922f6c19d848f928e2f5a20ecb15083a2c8205bd5fb1629001605380051619029e0538005016e094c55a80072d9a2cdc4b5854f08f31e1459641398ed2544410287be816f029c00280b702722c9455a8b35000e5e6c59b960b165906ee25c8b2a8273029c00280b702aa503c67a8c7102aa503c67b8cf10aa2251c67940b78376029c002825315de5e745928ab5016e1b9cbcd81ff166e04e444c41bb814e11e459c979d06be06ea23cc0a7000a094e0aa8b24842b)) (q (ReplayFast.packedGroup 6 0x1620ecc3692855073e1a681d8839b155c0e741b98a7257c20dac557285106ae1a295aa83535e6c116408f8b16023a0cfc27b0009066e1ad819a811302242e8419d935e04120cacf7120f9062ebcd8a710749060e0c18185842e3d8a0c1c8d5210105b68859007095e45820b5ca41127505a61ef8f1e82cf02b45784151af3a153c55a8ac919822b2a0a6cacd156a2ae45348ac8828f11443348288826f149c59541258dee1cea08fcf052cde41a207fd7470c6503ae86684c321dd03960b68b7881a7097c12e8ad6819f07340eb90af2b4e3ce202cc059038e547c0cf40b784c2097457940898796224a001c003000d00fe1ec91268007000c0448a7904f600141b78567016e189c17980e500aa034c150944109f6033c04680db02d606a40f78185007e1d72067d44105e60dbca7881f703ea06ac0d480cf007f1b6414f803e819f23644ad8010816f000c04480b72476024a05bc0b704f60014044894f000653242b380d30542510407284fb01d603fc83a80ce81ff0b9c0708299032206743a940eb84f6001406982a10112000c05b82e714f2532408f40e5800648ec04440b78112000c91d80930ace049413d8005000602244a780d3069248ec27d944101ca29e40ff94c906de047c05b930301d65f0407f40eb8ace122427d80eb0e32183472987c52a620c9436c9548823f047c0ff412584f6001400187f10ace0de207fcb3d05f62dd2075c56701d503f628b93ee81d713ec77d4089800602249cf827b000a0dbc91480cb0f725ec437089ad0aca159c07582f301c60614abf875d02ba03fc07e84fb134e07ccb7240eb811209ec00280cb00061da453c80d306920554a20813700064e7c13d80052f621bc44d694f90ed2059c09295a101d504de1b780d901b608fc3f04125a73e0aeca9182d5017d03ae0ff854f0cae2b5c075856d10d22154a598111182a097c61740d3800609ec002836f0ace31840ae40898006159c13d800506de022406980e584da0dbc1a4898f24d61eea069c2e7042902be3a582a8811309ec00280e5054207fca20800301120bcc53c85a1023e02bc3a8907503720b1406740af800629e404482f301ca09ec00282a103fe168408f944106de02bcb0e80e1017e08ec14840af81120394057827b000a594c15081ff2882000c1798a79026e20d40a3811f01c2465403780d300da04943a481b8824b074c092411f8a9e195c08f856c828f119c2b8811f01c23e140368972826f000c044827b000a039415081ff015e51041a482f306de159c1428f65032249ac2c7858b033a1d4c27d813709aa054c19d922312f904de233840707da15c433d8247270e047c09281d71e963c8c2618ecc824b45c489984c32081047e434917d026d02be00182f30e9e0a6c14c953f015d0396001808905e25c4a070ca852ba902fe54795ce815f45748b1908904261a5c0e98c1a811309ec0028567017e038c04482012a2a4682044c0bf000609ec002856701c20d241509441015e022431586150c4213ec1d587570e6209c4a1e82a6811302fc13d800501c2510405788d90f6a594c00881a900060a842b3875d011213ea057c00314f209ec00280bf01c20a840ff854f0a920d241b786e10db2039431586150e7e1d2c02a85830ef2108c137828f2c4a051c05a81a9015d039600186d90dc209ec00280bf01c251042a4834906de039406c80db02a205243da87c70ffa03b43f3832324d60c9c2918779030608fc11d8293079e047c3ad88f722ba458c8969165089e42ba08fc74107ea17da072c0030db209ec00282a101ca1d6c39895832c85039613d800500061b6437085490542159c27d80e503de07dc0d58407080226da072c56704f6001415084fb06de000c53c86d90dc20d24000828d0ef2049403f8407080213540a9810d131207fc2a7848e81c309ec0028273017f09ec002836f044e0d240708201017e29fca9f40e1844e51042a4827b000a0a841a4800314f20dbc07280e1023e1d5410381f90491047e0ce9549064209c4ac1824881c309ec00280e5000603843a590de81cb0d2406c80db0f8e062a070c27b000a000c370819101c21b6435e81ff06920dbc0b481530a4203940a681b50ef20a3c4e240e584f6001412181db032a039407580ef25a503860ff834904f600141b7810d029258f4ac68195023e0382103c321062e081a113c27b000a0dbc2b38215ac1e0572103d7472a9107e62f193b51f2e19ec3ab840507fe15ca075c49d189d039692e8ae481c303bc32b8a752f1d00fe14687788007001c0708349000609ec0028999007e12ec1b785672882039413684fd1d06297410384b70f7a40f40fc80eb0592085406d961d0f8e288210ac34913325324343836f0456054c123867304ca4c2c2c79167032242240dc82ab027a0e747bd40eb896e09b41a4964d01d507e625d8227262a07e2072c03f04f6001400194c901c2055405384bb0e56159c27e916913125e3c435917f01ca0bec37a8b4a81c3038400340cf819e3ce2070c03f04f6001400194c90ace05741c7836f067e0df4071894f014e03840a484bb0e5608540fc931912aa092a070c0a704f60384002422989120b7c50940e18976159c27e8c0d1f6e5e3c0708215228610e420e822f262a47c403789fa842b12ec395848908c2092c11441bf84f258da08fc913232a) (q (ReplayFast.packedGroup 6 0xc24241a180062e5a0c0c003166105fe0018afe8287000c562413380062b8a08bc0031715035e0018bac8157000c5d840a380062db204dd51b077e1032024c1a72d7e012404d80ab2362035c1a682012342250406c87b50f7a0ff411181810145035e4a081a705da18ac49b800e81370124b5f809b1282035c08b85e32d02003c31641178092088c0c096bf2362035c1a68201234225041b481172bf2023208bc1a703ea0bb406c87b50f7a0ff4051c1050145035e02480ab82fe088a051c5eb01ae045c3dc87268143068455d409b92820364024822302fe5afcb64863b04ea069c04d81e70f7a4a5204dc049044605fc1b482012d7e5b2431d89fd0682532c0ce84ef04ea028c4a086a901421ed4251872f02b9012602481cf0952012451c894101361ef40d3836902860124387813303fe055c0018005176202ac59841338092250406d8928809325040dd8341068e08740d396e903e207b4024813305da17e419480a503de0774a5f87db118a07cc4d98b292cfa2e020f9c1f31a265ac46c441f3879a59f468441dd83ba1f543d48bb9166e1cf45ce41ef95962b2455a86cb03de07cc48c8c0a83e7192455e41ef86524eb43ba414b823a0ff2099cab905da4a1c022820702961ba480a4049837608740d389412dd207c430e96bf0cde0da4a6584ef037608741a383410652250404d80a5034e0c349439493009201140f8869d0c524e6c09981ef03e62d7c0fc967d19d907e6480854d01ea33c42348cee83e733dc4df8d2683df07bc5f5413382662aec0f7c54d03432af42348abe8267068459c80f503de46fc09941ef81ea24046ae91a91abd06860d081dd0fa623f20eed67f166d06861ac81a08377250410089452d720e6a0d7c63b064a09220cfc6f9233221649f5419d8ed61db42c1416b84ae09545ae416586e24e720a8c5c503b904de4ff8213042e3d7209ac3fb026a44f41ef9108826b0f8cbae410780061ba41cb40dd80062d6c57f82511631033e1bf8b1e815729a45d6407d80062eba02ccc9b0c961924646400788420592002cb5b0007000c02c800500fa001c2358b36800b00142a9800708f1016600380591569001e02c8007181a00142a9856d10d61f4ca2b8059000e001456080590f4e2b2a002c007000a0f0a003c0072f3601f6b898059a81e02ac03e83590aa6016400187c1166d02ae002805900062ce203ec0590006094a02cd40f00fa02ac2a9835900b102ae00280aa81870364b2940ab973e299c5de407d82aa041c17b4059931202aa00bc25916ad001602c80172992001200bc00300b22ccc03e801701860d34a7d8006802f005c02c825f15dd005e00b80591649030e002805980fa0164a0780cf018653244d694f9273e07fc378854f026a1b3c3e040c381ba033c09b8a67018504de067940f01ba04da09ac6cf163e2d34bc8945b026903764b5854f019e016406e816b02a25324a7c81af03de32d20a8c0dd019e01644b5816b0a9e2e640d781ef16862c54254813984c22b7a06ed40f12d6153c067832b04f62624003820f06ae037458f4137976a097c58240cf819e26b402c410794ce2d5a067c01703fe503c06740dd86e61da41a6953f040248140ce40cf96c205ac5ab4059802e159c02c815c81872e64047c25f15f50166a07808f00b2299c5cd408f80b2559c4574059977209ec02c808f273e48f43788b4d1a22206c3d4926f0e6d01660ff80591739023e00b8b6080fb5c4c00bc0c301ba005c067808f0fe201f2067ca0d00f9023e04780cf01ba030c09b85650402005c1a083670ed207fc2a7810702aa1e8cbe480cb11ce10dc16887470482087c2b780bf10d630a48de8bbe820f055406180cf01ba023c09b8341020d01f61a0807d0402182c3b4939f057e239a083c01703fe153c21b856f10d62cdc8de815081bb11ac00180cf011e2ccc57781bb166d033e13d808f0ace033cbcd940f020e124c0828958819f033c4b58155121a2b2c5338ac0819f023c06786e702aa53e40ff81f9121a2ac455f84b91595033e0678b0317722ecc25c8b8e819f055409c80cf2cfa5e4c06e40c388d600142b2819f011e0d9c0f986e702aa53e4be4923703fe08b4378890d156e0d6c0889187100e45fc1358341018507ce0f9808f000a08844b58155019e089c1058ab2844f515cb3e87db160623142604221921a24cc0aa8ac883e700140478139976a055456582c11085037645e9422819f2b1cb3e8bb28187159409c408f82aa0884385861929920014a7c939f0dce07cc047800303fe061c11380dd06820c2c492874308ce030c7cc822f000e48ec896915d221e0f4c0678bc2844f00144868ab3056a2ac2110c46b299200149cf86f104422b244578aca84435324002939f0de204b419a890d03fe25ac91e94570f5a08845a58269163a2ee4581835b0ec20c42110c005115e535c2a88b9082cb05945dd4203ad9a2bca0fccac703f22d220e0c13b1731030e11082230b9a080c02484430185061ea6494f903821c2c30c8565246e032c336939f0bd60bd4b1081f5126e061c31c8226845f153c67d422d961607e455942278eb61d742e482d2842b187435441f98a6607e20c3c6a50d5219b40c342078c4a03d407c8bee83f304440bd41f7862e54c20f9c385273d07be1ab87c080b3153c463852d0d9a4c8cb68402d805a) (ReplayFast.packedGroup 6 0x7bc064838f030103263668a030e6e288c099401b828603dc29c80a901ae1f4c427917f278201f40bd8767028614e41b280a906c20b8c00d86bd233607fcb0482352e2208ec992401b85c609b41a2876706ca294cb2d82a5259a48fc0818a3701be17cc00d82090e4e30e42ce81a720e6285a00dd609059e006a05cc0ab03ae02cc1b280a901ae050c37b835d0f1623343d480b903fe045c32d80c90266068407b80e32bee006c34086cd03020bbc86e90e91fce136c9668103265e5862071c0e32bee1b340c040c98dee4faa05cc0ab03ae0d7406b86f70f1623343d48809055e02cc25d872b097602ac1ae86f7055e08bc15b958f116a044419f8395129a099c0cb86bd026617e417781f5204e485415340a982ba06340c380a90286048c0c081a90156075c3f881ef05e20d9405981f3017207fc08b81bd00fa5b3406481cf092604cc27b82c0837b1fc40f793f511961f4ca6a81a081731fc40f7865d017206820d4c1f3298a1b9c03e81ff067a0444bea81a0824702a40c6818703e6050c13480b3024601f40d08a5b2cd5048e07a82690a7e59e4b3687d122fa20140d481ff0222048c0de88b7057202ac0e387a3026506f63788701273e02aa0d4c6e7022e59c4055418d830e07cc0a18687040a05741b28c61030209a4a0581a0830f05744f680a882f74dec0c04171acbe045a054c0a9028605fc0b8818102f602cc08b82dd039e5e6c03e864b066606820bdc0a902fe02cc12f800482e314340ae40a982ba050c1b281870de202a4175818d030205c43138a3f0eaa07fc35e896f034105c60c082eb02fe04cc0b896e100f905c629f81712cda099c16d810d02f5063617583650fe2531419f82cb06f2486c988807d2d2e07fcaed8077037a14fc3ea960110a21af48cd81a081530d94630817f030e07cc0a18687015214fc3788181031a3124099418d85ea189c0d48754830f05fc0c380ab03ae1a1c0a1824f03de1fc40c0818d015207cc29f835d04d2312409982f508120a020c6c7f1030203d40bf82eb085e04cc0b8818d1f8a222c09b424f86ca05fc0c380ab03ae050c1af824f0192318403e81812cf21f448be83390f1d093e127817e86f303dc0d04187a99205740f78187049f093c0994367a79a045a19cc669022d0cceb3b91bf0ef50a6e03a8f8e8503232c40391ac840b02a4508807c83af156408b41a98d7a0cca054c07d01660a040d081f302aa05d40a180ab01ee0d74054817f067200d43e887d522fa1ea4a6280d70006045c2ac812b0f1e19a40f780e302665ea435e81d70e7102a60ba836503e60d14612850d2bca06a453095a50db6000c0f7820505de0a6c2c18133150202a430781990d4217ac7ec4333a3a61652140d79b068a07cc0e7815503020d940a1826901ea0cd429e978d0faa200414086bd184a05fc62481a102660cccb4b80d6859f08ec16742d58e961a7a119c233267500feb8e803f05aa3c5a137d1750d1a09ba104c58f0b4507161218209048d06360e1820d20424ea4950818d06ce085c7a84091913e072c430401d8122071400e4367a1c2074c0eb906700823bfa056c1cf015a050a1adc433114618240dd434d95762da43e68b50867716fc0bc432795722d5cb058b6086475c2c56543119fee0c44802425795962b345608ab704ae2b22188c3d31fe10c363088a6486170c2c1ed83d71e5d0c2e8a383d91e790c163748105027e018480a43038dd2041409f80611fd10bee85d90c507aa3be20c5c627012502a60d0979b039e028c281818b0151068e19681a306ed0bde00281ef04aa04ca16fd0411e7e048480642d587ae3cca168cf3108ae3aca162d07d21463c9c774403f87c600fa160c46d2e190afe1fa935e85770aac13682fc856b0ffc31a42b38a860aca146c28d13ea21fc3794299a5c201e4a22428d93ea0a341ef83d11e310a3678683d921e907762c59748836b06d49ef41c1a7861b244608851037102ce0ee8299056a049c5db855703ba05645ae832f01662ecc37a829e816707741468bb5056a05645ae832f1732049c5db84990a86502459980b316925f54481810d0d7a4fb43c1947d2fb20c54b67412783ba0a345da82b50abe0dcc3cb91e7281e1bc45998ac703822ecca7c8b490222049a0e0c28d176a0774a078ac723ce2ccc0e082b5973207741468bb50a8607fc0ac815716ba2b1cafe87d510020ad45db93f923ce26b491e8b0116662ecc1998b48856b2e640ee8157158e05644e18b5c853f0d64abd4127824e14140bd428d83ba0a3414cc157158d0a361468b5d053220643e995fd17310a6614c8bb3051a2d740ee829f176e2374410429f851a23945ae429983ba055c563960b17310a3e2a1976a851b05640ee4289a5920aec13cc4e500f24b64a85427585e61d6a139d099221a08dc7d142719e6e3bac11b8eac84df1a648a7426b86b220fa132c4f9090e057a124c1490491097636485372f41095e37b835d0d9257dc129c83b060622aa0dad3b10369016602c8c9c847b0674294422f83e6060494680aa845b01f406b81a127fe050a113c6490cc908861ef83d52139087e82a81cb1db10586201816084170f7c105421d83be01c2001c00312c9083e001845a8417000ca484207800641ba0fcc003090107ce0018b4683df000c58c41ed800611f20eec0031755073e0018b7c8377))))) (q (q (q (ReplayFast.packedGroup 6 0x14a421280252d4a02a422280aa815302a417d40aba6de04dc5588af319962bea054cef71dea0f6485c40a38146026417c40a380fa0dbcb0c810d122e0bbc1508003127e029c12b96e72faa2d5c5a18b9b173e59445c3407d80fa0bf404cc159015101f603e80858916000203ec36f2c3258f4100831706420f3c049811b025200040ab878106061e0403e801b03ba03fa03ecf652f090146042800c807f105401f800c80371044146800c80235d44006400587260032000c0a90002035c002801101560d640d080b12e1601f2008c003281e0684054800101ae001403e956704b9000605480050002028c001801b03420d2416581ff00221af436f807d0a6e0cc43bb80dd05ee230442882a2802302a4002800103de028c00d805104a205fa000c0a300360b9c136800306920da493587bb2cb6028c00d82e700060d2413682a50002044c00881191285006e001801b02aa001200dc01b03fe03c442d881f016203bc03e401b813226b400d40f18036559c078411790f629ea078c1f3022206848cc8555022d02660d080b100fa02a400281f306aa5c2c06b401b8152006c0bf80ab016201f4002833103ae07cc1ae80a30006037414f81a30e02073c15081fe803702ac04c80b3016201f400281f314a2028c001899903de205c8be801a8133001404c80b100fa0014077ca5103e502c6001854b23ca028e0548003000a06040d08919281e01f204cc81722fa05c2018c6c92b7100360068b5102b2028a006c00d0062473a006c0a326b200345b8803106ea0cbc587835701622dcc0c78251164e2bd404c9722816300c458780a327ee51da006c0a30162237459e817515760cbc00684f503fe312c5b4400d81622dbc01883750e1600340788718801b028c05888dd167a03bc0ba8b6f006226b40ff8111273e1bc40068abb195e2dcc5b28b270a76265a077c17515760cbc05180b111ba2cf40188127198603bc27a8d53189607fa093c0a31296122c4ea86a8816305ec5ba4099830e05f44ab8b3c806305ec5ba80a3127e00c4106918c806308ac0bd80a315ea2dd40ab8769127e049c9fb8abb17ea2dcc0968761031a2c9c41695a1167a099c1aa8a51102e206440687d322fe52fcaed8a7b291a00c404c86432cf602c20c6c17b16ea028c488967d06aa2dc446e8b3c830f0b94232417b86b20dd41a6817582ae028a099c4f5001a11d2078c2f32e45012e28b851c801b1dbc343804b040a3e543b7868700960814006874f281212d43b786870096055c102400d8ede1a1c025820502ae04cc3b78687009608140bd8175001a15fc078400d8ede1a1c02582050a860034306862723c60c4c0fb40f182661dbc343804b040a502424593f7091a00343ae86dd074a55cc04980f082f71dbc343804b02b208120bac76f0d0e012c10293f70286003435041438c4e2b3a078c105027e03c2099c1330ede1a1c0258205001a0b547ca41338ede1a1c0258a3d0409048e5ab896f164903c60638f511d723f947ee83e12905012ea0796e102ba003435085431f2a478c3a6874b0e7e0c54189831705b60924025400d8ede1a1c00681230409003600685431f9203c43a58f9481e31aa4006c76f0d0e0034102857f281e1dbc343800d040a122c9fb848d2fc2520c2a191e3062603cc36e83a5298a1a74078934727364b642ad807902a503c6082813f0621003607986d70dba03c4a0794c50d3a1d9cb7081230a86122c9fb848d23c65f841d283150626520c0a18133159e0bb43ad94330e2e181c0d6863d2ea2023400694150af104ce27a813282874d1c9cd9608826715d43a0874f05b20b6c2c8863d112d048ea0796e102b903cea0797a91f2a0572078c6dd13b503be4a5935c81c71b24129873681bf1a6c8b540c986b2068a05cd0cd21860f4486c40ad86de29b40d740a982aa000a00dc3670155000e0ae83650036000c448817e8007050c00180a901ae02b4b3e8180815b083400d807d2f3602b40638f6a8037000c0c080b90d0e02a406b81432cfa01f4102979b05d2073c099853d26f61f5440087a9020a5e6c0a180f5066a02a406b801b02fe031c0568f548037309435e81a10506074c39e400381721a1c05480d7028603240018565245a19b49cf86f101be0cfc13682e32c4e27ca001c0a901ae050c001801b05c606ac03e960b0341006e0a180b90d0e081405580a901ae075c0f993b9119645fc9e081a0800702ac1b280a903de0d7c1b388cd119e20243fa801b05c60bbc0f98003026606644f393d92b1e043418781ff2c32033408b86690471006e0f780a901ae02ac1b388cd1012232c8bf87d311a60d7c3b1833f028604b400d853f067a576c9ed877701e603c4133826d0d8e1afc40981f3000607ec0fe819a803702e4343820500360682064c33f2b4a032405581d701de02e434380a902860b8c0f98003040a0d74bdb40df840a0cf441d81a0819302e407780a902ea08b205cc0a9028602cc05c80c901be5e6c0e7939f034203dc07192cd0246045c249846d21b1048e05980d705de0a5c96e81332b7e4bf42ff908f07123cfa071c0b301ae3fac17781332b7e17fc80640df82860de4054822c8193050c05480d703020324b3e807c8193050c0c080f501665e6c0e78105022e124c23690028173068405c81f30156075c05980a901ae006c46588ad27ea) (ReplayFast.packedGroup 6 0x6ee887914302d23ce20dac1ab0d5106be79c81af02ba457206acf31028e4492048c0d50121037e34c80de835f44942bf912c801f2504b52800e835b19b44f941ab891a0002093c699024d06260c4914083534b2434e8246834f0dbc2af95608343031c1008952813b02740d041a39e3e04d4796401f85c219b400f41a1887e10a20cdc06f25e5012e025896c8333176c15888a8830349840c0412b80120eaa091c0510255040627c89b481f71abc1c5402181f62d4c3c0802103fe04041a8834b02462ae207dc02103fe06641a8834b069e2ae459280fb15e506669f4800080430084a078ab88043000491e8b3b01e6150c399939f0d5e0084371888282031af436686c9164a04045b04197955e0954559416b95ae05ac5864087879e021a0c7c3cf0c0106361e7860483030f3c0f6417f879e06ea0bdc3cf0771020e1e783b6801b020c006417587c200320b9c471001905c6234800c82d30f7c006416187ba0032040c081001905761ed800c82ab0f64006415187ae00320a3c3d5001905061e9800c826b0f44006412d87c6003206bc5fd001902b606b912680bf017c05640e9863603a2094c3dd06b5049e017820a82370d640da411987de0a2208ac5e902a1044e27086b4820f170c0b04101851e0002078d1e7000103a616680e881df4d7cbcb807c81bb005408040db88c6142c22f40218042478a06cc70914d5035e81c84c322b5030e10985b90462098c3fc87f7111e1a0c2c240c18a82088cbf6844c816302c405940bd95ba196c575404f8b96013c8fe83e507ce0004947858100f717d403d88de8177525c55a40b5a0fa074477c40b1828e114432f8b20815b438c34990d0813f511c900407d826a105c006407988ee003202fc69b0d224352013c3b1001900662af80008007000c0138019001a12241b780010abe028c02f81530536261c34f405f86de017c03c81491f1e47ca013c019001a12241b780270c521a8c04c807d0b42152406180bb0542217417c81410482055ca198783020d01f60018019001a1d6401384890c5202641de83bf02ba1504279858700fa257c2238425004a03042e788f1129e2584394407d8032003427985410912027c20b8ca308824ba2013c019001a000c1df848925e6009c03e8001013f0ef42b1854109e623c42c38417134e0e8422084df047901f60138019001a000c1df83f311e202d404c8563299e0572013c0030eb2158ca5b8007a99e0002001c07d013e000c00c800d09121a1c1b78001127e157c0ac81570e5607fc17e963500be054c94b961b004e001c8ba90d71e06082c86040038b420804ace872b0006080405680bd0632253c00c800d0abe269c11486e904ed02b61b781492c79027e03e8019001a027c24480ad074602ac20740ad86de02b40a4811b022a06fa056c00d0ac6269c25084e9015713cc000409f8ac60dbc01e919500d2054a03ec0192d3a003202fd5211226030200cc3cf015213fc05480010032122c0ac82f9014e0bf448b855f127e017c06d83cf08560a8403e80ab0bf2079c04f961b015a02c405cc0b91ec2084c7b640b98422085c83b40b195622bec58183cd160902b6000855f0032122c0ac82fd01561874215805f127e0be405380a905420f3c06d807d013e0eac01389172c36079c13d81c30d0e08ac056907d032a51a40b940ad80320004245815905fa02ac30e83cf015210ac02f893f0abe0be405382a101b601f404f92d103ce078495281c301620f641158ef327461fa49058ec51dc251bc7a4409f85fa184430e81e703c24a9417c827b122e070c06c822b016202b404f80d701720f647698ee50b7a4e8c3f4920b02f24d5c01380c11d4502e6784907d27a6425c2de80b881af16ec1e883d520fa3ba401d80b9aa3e4e8a04fd2a5015a067413d836f21f616ec04f822107be00bc83e81790fba1f8c341882911d2162488f888d1fe9027e2dd819d04f60dbc7738ed5007605e43ee87e30d0620a42c48ebd050e027c1928f1d121e4b0c26d8ec6816318dc37286b1029213c2056c0b1015a3c441ec9104816344840b490f6815b0f441ea8f2c81570dbc1e7805f01b60004245801902b20be415082fd122e02b4120823f052207c420f80ab011902b6000848b0d4d02a64918000803302a402f80db079e02b490391fd0032024a056c0850152017c06d83cf011a010c05c40a9810a017c0548f0521b20f6486640a981b60f3c03ed39b240e1a9a03bcaeb15be2ba456b836315cd017e04c807d079e092c0ff868708560dbc1158001127e157c24581570e56001c0a9952101d2244c03b808d015202b417e82f90386245c06080d701ba090c18b80b1076a017c84f40dda43e1aa206bd1230616487c06b407780fa0dbc000855f02a6244c074952103fe24fc003872b02ae122c1e7824b0d0e10ac115805300d601dc054824305fa0be418b82010386030405680d7016302c47908ea708ae025c0fc40d7a246429c7ba83b107662122058c3cf07b20f8c1ef9131225643e40f3931d25a20aaa056cfa91f5a0f6475840a980fa0f3c1b78001127e157c245872b000e054c86b8f031d920f64865407d80fa028e0ab800080fb028c03e836f2c32046c1e78001091602a404682930157010c22540a9891615040ac8a6d06de586408d83cf025204540868563123e1874056819d093e)) (q (ReplayFast.packedGroup 6 0x70457d40d581aa03760788aee81ab00040ab8ab1160604ec57d409d82ce2ada033c2171d41003e007804880c3443c0bb8f3880bb178c97b862c80a705ac13080b2807b178c31a8631276a5ec4110403981aa441a016c039005a056c86c403980a600b4b40861d016600e434690eb238200f497b40538002187405980390c46188402991ff0afe1a348b24053800215fc00081590b823e5430e80390c421714a3e803d22ce06145818a2b160900f60298623007a078c1b89333000217047ca802d0b8a1884121954f00b301848764053800215fc311805323fa170c02240538c3a162c01686210c461312022c9e902ee277201cd0e7005b014c01c8231005900e60eb805903c2019c856402d8386188c2e085c503d600e402281d72f2e4d240f984bb0b5608a402e91612086424463b91750c260ac4108802d02423e0413d8f4d201d017602281c30b56188c2e085c503d600e40eb934903e65e5c25d80530b164804114802f00ba0e7c411882b0d061e9409785df22ea31dc840946f274a05e48038f7904f604f406e405d8c42188c02c803903ae4d2402e87892075017602284af038616ac31185c10b8a07ac01c81d7269207ccbcb84bb0c3a0164029858b240208a42e1858d00ba02748408fcd18ee08d450d917505ca0ac4585405d8fba1a0c02e85db012e45d463b816d259e3de204ec02f0b16480400a84bb0b1a16ac9d2817904f61b14366819922ea138c63b84dd1cee05b47bc809d021106662ef819884533b6c7658f411e6a00ec63b91750bbe1ab42ed82b10fd21fb48f0920b10be0e7c0bc86cd0e09075e02c81d7041715fc00041d783ae07ac79c41d78b8a42240f090af00b200e430e858d042611fc8b281192969014e02c803925923edc310862300b200e40eb805303c2489c96485c50b5615fc2808f9f1f423e2c26b821311fe3efa0ebd2c91f75014e022805900724b240f081eb0b8a1874311858d0b16070c7558ea91d5e22843ee86832402014c961820b046a3ab2022c5c300b2277400040398002170c02c89dd008a075c311803902ef051c896403983d600e478b805900cf15fc022c23900b100e602c81e103d61874311803900ce3bac0eb849480731f7401c805903d6171430e86230c4216342d581c3045200eca5488a102f249240bb8f3504f63a9450d81051aa2011404e84ff0a06151401285752c5908a60f592f11dad019e0e180670d064e8c961822b041707ac30e92f71e8d00e60f081eb0b8a170430e8623038608b401c822904163c7c7788f4112ce49ec3ee868327464b0c11592f71e8908b675e8eb71d6a3b04033803b12ce1f7434193a3258608ac97b8ec2845308a4257805903d6171430e86231daa3c6c13e82132f8622c2114c4af007207840f585c50c3a16ac0e181f3073e208c41586830f4a51bc767806727464b0c11592f71db907ce215861d00b2188c24841d78afe01620dfc067077501660f081eb02b617142e1861d0c46070c83e81d700b208a44b387dd0d0607ca02cc23b045a056c0f585c3244e01645318f0880b308ec1d7822d02b6188c2c5824900b206fc0908ffc80b3056c0f0823b244e092411685c503d6170c0eb907d0b82188c31085ab0386259c10987e3105201641cf84ff09ae092c257838684973f4c7e088ff2001092611d822d0b8a056c0f5907d0b823ca47968ebf042609f425788b100b30164000423b83d6170c31181ba845f43f47928147223108b611785c502b641f40e181eb0b86075c311822912ce1f74341822c845308a4880422d83c207ac0ad85c30c3a188c0e181f3845a188c30e815b0b8607840e181f3212e051c84e41f391d207cc97b822b274644920f9c1f3220508b67848f151dd208b49d1822b25ed08be311862125d6170c311858b0476188c02a822e847b134c1e2422f8c4616342c5822e8477112c09e92cd240108d696481e1046a125211cc61d2c7108d612394b518ee05920d1d2e927a1016621581e103d6056c2e2861d0c4618840e1849120fa016410689492d0252a43ee86830566068c11a822d25ee258c0248341068e0be211ac58d0b165e5c9009349002610a49b692e313c508bebcb92012fc64db20d1c6230c3a056c0f5805905661514311861d085612442e085c303d6162cb4089452402068c0e185c502b641f410694a90fba1a0c0f08621045a4bdc4b1834700c108b61168f151dd241b4795422d828e07cc474909c80b31714215849120fa00142e0858b045a3e54002821308560162116c229240259640ca8afa845344740a38f28844322140b292f6841741e40a38ede82b718740ad80b2841305a47a1415b8c4608240b9862102b62d540b98b8f02e617e45438b8682b7188c310817300022e3c104815b06da2afa104c0010c4605cc2e08f9517210816353829b003507f615d82fe83f707d478290d902aa04b486692e121c907e68838f3102ea45220fbc1f903ee05a40b08efc83f342ec77c817521a107de77a812d217d07d678290c302d243620f9c14702d2447a057c751015d07be0f7813502aa3c4a0f7cf2302d243ea0d1c1a322423cb40a3910483db442c0ba915683bb511c95a41d7a0fa4f4c01d8f088347068c87b81551e21068e0b481a283a73c0486a81552191073e1f383a6838f0cbc1968ab0837f44fc88e9771206506f68ae812d2285) (q (ReplayFast.packedGroup 6 0xa8c03c8b9301eb03d41ac813b8f9a2e1a07ac0a3157d01e60fb846701ea006411b8b8f00f2097407880ab01462cac5c381ff02762afa11bc0af02bd07de0fb815681eb028c05980990546055c0fb8b91157e192412f84350cca2be440c80f5004609845958b41030e055c56e81f788da02ca06fc5d30c0649942ed40af841602bc3a886a901bd071e00c8152827b05a40b08f3e82133c4c096911081bf082c057875101be02ca057c20b047608e40fb9797038e0afc057893505be08da057c1f7057e08e40498615005a07a43a582a903e6071c057954f2eca04241a4952f0b06108c09e8448857f08ec11c81f72f2e071c01c41f7838e08e40fb823b057e08e40e3812a855308e410582a90476071cbcb82bf03ed0af681b816120810aa611c81c7041600e4154820b0472024c313807921b10aa611c81c7041604aa11bcfe11fba04d47ef41fb9226028c91f41ed856e2e4a0e3c1c70472082c0f681d3a1b243940a890cc838f041c96889c5038e275411c973f0b86041c3a2820b03da08ec489814903f64ed431881d30bd2076405841fb847608e4b9f8913020e1d1410581ed267e1a0405881d2838f189c04c823b03fe028c11c92d1020e0e4415481c700a23ae20f6c23b04720b8a0e4c2bd205d051e7f78ebf028e3fd20e3cad7155e05ac56f4141848602ac115411b95ce2b5c575811b15bd04ae0958141026a0584899412ba20e04ac8a441a385fa07ea0bcc1a3038e05e40aa8f3e83474524892815d1e6105e60a881c68283441c87d8151222104ae0a09124801b003401481808173088c05c80d481a300a400680d11e363ca40a88f3a81a303440968155225d03468a2815d22390036006802904124532014c20b22c500360d1800d025603448fe911303da00a49b781c8805347f485891571a8631dc81f91750bb61fa490582e304861334090844526de402c7be908b270200a42d5858b02f2480413d8a1a83db00cc88941a393a6444a095ce851c8a170c4c0410f90ea51ba068c00d1e1e3cec019c5c30256481a006c00d1e1e00cc79a409f83e610f40d1403393a60b8c9b78edb0b66136476584d722ea133411d8243097636d42fc84451d4a47f40198eef0392176c3f4920b02f209ec0408f412306027a040c735021d0036006812d04164532006c1ed01020034096913f01a2090c73b91fd215a08dc3d083a7200e002c0048121090608a4908903a846f090c25d812d227e39dc02881f3087a021429492e90166137c8ba80d72076066409086ad200e4d9c8b040d1914a42b42eb8ec9075223249a3903b08863ecc8af8f79046e025c06842e3a4060f142c5812a85c3480c1e280152e2907b609685f903da082c88041cf8086073a154d2d10e964dbc15482df814604fa160c2c10cf5071e899812d1e4507160e3964a834b0da40e24163a2863ce40aa912c821f1ab40cc40d181a2043c0d240d182c61e7c3e180d085b710c406142d9a59a278a16ad15d221e05848a142d38416059a167c2d32a150b3679c915d02ea443a160d50b02ca4c1a15ed02d026a40da15dc07f2d7604b416f429f845e0a6c04981eb053d0ae691083a52fca0e9c2c594ad007d001600290fc856f05c40ab42b383e6112428f822a845f08bc1598f0b026a3c5a159c22f02aa05a487942afa156456411b8fb0855705048ae42a782fe182499c417382e602ca152c1f3235d0a8e0ab80b308da2d520e5d09b03963c4a150c5c12f621d5a14fd0c7219e04d485e429b852e43f4879815122110a5e14b9119028244f214bc13502c2449a01ed70f25dd000601e8000808b01140004101820200020d3c1a70001012e0258000803f007c00041af835e000203dc07b000104ce099800081830304000428f92e20002146c88900010a264da800084cb09940004283923e00020afc15f000105960b2800085030af4000427d93d6000213bc9c9000109a632a800084cf4e74000425d8d16000212bd7ab00010956bf6800084a75344000424fa7ee0002125d29f000109268f480008487156c000423b89ea000211cc4f9000108d62ae8000845b121c000422b8b020002114c57d000108862bd8000842f151400042118a8600020f9c5410001059e0b3800081bf037c50c914883c715dc00041e19e8e1a4c798408388aa176404141898312075e34d80b282b30564000407980f2055a008c41300210706000803f08ce06ba0c7c635005a18b20c2d343031d06067a1914d02aa44d20bbd6830d5105b60d58a2e81070604041416b89321e7203cc0790165034e06a80d30165059e79c89dd02ea45720adc635005a471201cc1ef007105662bf801a82af00040ac815716a62af40bb8b3f02ce2e140b580b302b62e0c9fb816c82cf00040ac8b5302ae2af41ac816682ef00040ac8b5302ae2af41aa816682db097c57b416b8002055c55e893f162205645a9835702cf1f345bc415b800223745c0967d16521da4059825f15ee20b412c8b10825f097c0594109a59a4c1202ec1090c6a00b41b891c500ba1e4a06ed15d2f2e44b206acafb1606026457980d5160a5bfc9e188c5103e20ec37880dd2d422c1a06ec001273a0d4cb8540d581322bcc06a81ff1606028c5588afb2bfa1f4c40c8877160e48f457888f901b9035606a809915e504264f2802d0c6903560008b0301aa2c14b7f81571562) (ReplayFast.packedGroup 6 0x26e9cf85a5019502464dc81b880fb10f492085c700f70e0429440738256082c0534071810a04aa033c06703fd01a60ab80d50ca60032033c0270009015e96a92c7037d014e006819502aa084c033404faca20012012c01b0286014c04c80a3004a02cc027805704c22d5202bc0b303860004085950b0cb62d8c566832f02462e7a027c053003600940e1806900a2000479b40258036014c04c8069004a00fc0088443009e004401f82550445014e00d8069004a014c02b405faeb203f202bc08502c5014e00d8142808f08b405b401b80d2009400d81590416026400d8283007a0e84034801b004a29dc05781c300be0bf417f836b00a603847b2889504360a4402380fd0b3e06dc05f4053803201a493982c70f7a0244152403d803601a40128178803702640e1801b00e602bc02992df0bca17a4968808b007a01c4034834305fa052c0fe4053803601cc0128069010a00e200dc1c3015e18d411682b50132017c17e805300ae3e6c059801b059209ba00dc0af0035015e0e180af0c6a0ad404c805f05fa006c164825280a7070c05786350132017c17e86f104a6070c0578635045a01c403d805303a241f2029c0b3038602bc7cd86350132017c17f806901a61a4c02983470402015c13f407b838602bc7cd8635045a0ad4038806908563c4c7988ee103c20a9a038c1c3015e01c40348025010a01cc9b7803880e702141ff807a80e30ad431a81150132006e029822d00d2070c02f82ff05fa0da4048826d2326009400d844b2a6e007202fc07300be08b403480250386014c038807d036606c404d95e1022a0e84056409b8386026a038c22d00d200940e180710bde06c404d81c300e228cc08a83ff015b0e340e8907d024e417a04dc01b0e2a047a03ec3692bba0d0c0ec82450b8a1794192407380d23c12038c1c32bba4e441a1405f845a01a405982611676017c5aa8069004a2d5c5af80b3045a070c51980ab03fe1554088819e80bf017c0388073022a02d2038c69321d501a6034809900a600640e180692662026c0a98071012601f405192cb01320dac05782fd08165464189831b0f02555c0ed804102ed01c60e180708137070c049919507464d14125408b815e13fa03dc60f0c36026a038c143012501a603480430386009403d807d012601c4045961d08020e84123806b0c761ee405680b783e60502056c24703fe02b40d29582815b06240564069838601f42258069034d01ee03e809500f501f6116809280f7024c26a840b0511013e05b80b2804b05ac01283e7028500960b5807b00fa03b4012822d01ea04cc1fa804e8267092428f828881eb08b40f98141262903b61f4824a80fb01ec0b5822d00fa0fa41f982b280fb48e40b5407b8386066c0b5807d2472009403d822d01564c54027407b804a05ac144807b0039026e0f989b680fb05ac1f9802500fa01ec144407d87920072027c1330165011e0f997bb0b0500960e1802502d6062c0a2804f017d00960b5818b00fa026c0e1858b07822254116824b051a1c7c02380f5084a064c0c880af004a0a1410d80ed05860d9417e409b838605ac116818b0496026c1fa80ab262a02fa04dc09b01e9062e11681f30bce0fa42e289b680fb05ac03e83f501564c54aee407d83860e64116807d009e57720b7c0850d4d05ae0e1809302d647f405f416b83865e5c2f3824302de17140b5416f8c66001c318416b879247f400e40538386014a0a2c06f267904ce162842d0d36087a07ad2f300f9001e057800681df02bc13440a98bce063a002c09901462afc002836d01ea2e4c5c894c916aa0014399824f01aa094458940a1810a001c07d82b926be0a6a002c145000a04c405080ef02da02bc04280a9057103be0b680af010a03ba050c16d015e021412189ad051e0ae40f680a101b205ac07d809326764ebc2c58275026505ae042920707924d2416c40a182da02bc04280a081df03bc050c29b031608ba002c145014605b405780850032001c5fb82b9014200146014145828a026469941459aee02140518c05065e05146c080cb01e6048c629816f247a06b413b8d7b09fe00b414b816a82df02140518c05028a3604079832f0246314c065866d06e634946258d7b042a1baa0a2c145014630120a2c3590f9a35da0a1c01905110466042849081bb009c06e4085814606ac08c8143041607740d581430232082c0228085035648820a1c1190416050c0d58085140e06ac0498085044648340f480a6828706ac04281190416050c0a2920d014d050e08c820b010a06ac0a1869d2fca029a0a1c20b0356024c0428a070d42189c11d411982320f2445d86a0823306ac04289d30452082c04c8019010a06ac0d4946d023205bc904934925925e5c2f38013128a054cb04870d063a0c7c0da92e9085216740a18728836b50fc2758641093e0c3456741a983560b4a0b7c1ab23fa06a207dc2b900f903662cb89d901b103cea6481b5046a186c00f862902da028c065939f06e619b407d816f0fb203cc04c82fd03f6054cb63968f02060aa20fdc91303f60aa6b9083028547028c5664287850e041211dc2230475077623381ae814f44b4155910e807b02bc0ee80a7007908ee0c180d484730c8c56042378e5617ac39386b705ad07b60f682b701e907de89d915502aa3d2a07ac0f501322d5203cc1f70132)))) (q (q (ReplayFast.packedGroup 6 0x4bfc057804d023202bc97f804d010a02cc0168a15135a009405e800122c900b631382ed03ce0bcc97f874d015e00b401b849103e600e4221843d01821df40c18508806f02bc026402d815e1d1c97f81e705da189c0ff9797005a18540ce8019273e00ec248803703e6110c21e85290446060c24b8b07039a2bc201dc0af045608bc0f982b8807302bc97f824303e608ac01bc00d26920112019c1f9027a0422017c4d1001900ae1688f22802b0054006802b080600bc21c800504ae01e2017ce7f002a44b4006802b0806443c025801b03fe130c25f801901460a2411580792dd214ac10880f302da00147bd84530866267a015c00d002a1e44015915d2c3a437c0e18015225a175400d8065001a08740f290af211209344408683249e4aa4088817a805745747db8015040e44b200ad0df001a0fac1fb83f12286443c8ae80150386077c0f290af21121a6c02d85d7117e00ec7bd85b11f6e10ac0414015801a0fdc8ae83eb221e0fc48a1806f25e6016c7bd400d805600a400a800d0036024c0e1802f2fd6077c10580a7117601bc149915d1ef642249bf87dd0d0645948578063258500be014820b21bd00ae014820b001a024c0f590de80530034049802903d6005486c83c9219a04d48614029801a024c00a812b00de023414980410052436499b81df011100a600a800d025600a499b86a703ad00a600a800d02564cdc8b686a70d2602ca00ac02b001a00a498480430126257c046933300da00bc0f58037002a00ca01bc4ab001900ce019907b1ff242847d59139006e44ca019c03302a23ebc80190a922a641f401bc10f269900ce8b78fb92166423c806946f0bc24a22017c00d12be00a408381d2802b010c046801501465262015c00d2fd6003404981e912be074c014c00d2fca0034021809303864ccc105842b088609541d585ab22c63edc7bd9089012e08642c9400d8052082c014801b001a17e40bc802b005e3cc40b08f130bf205e405784ff26de12ec26b8f4b23fa48044138ef3230602047a4402f803605d4096910718ee455401794ab22a500be0968175220e4dbc83e81d5015e13fc25d91fd010242a2015c00d0bf205e4014801b0b1600ac0ba812d220e4e0415d402b8bf205e42f885f50bda165c7988f471de63d2c0b0868f1e2600ac7a485af0e6a037c01e920d104d00ae2c58597015e511c07886e4801b006c0158f311e7e00342f3802f006d00360158f3f00663cc49108f13001a10c40ab4037a44207ba019c02b1e7e00a4057818f0d0e3cc402a81f3007200cc0f78f2325a2170c96f805f00ce271476281e7099e090c770852903021a9401b8423124e1f64bfa4033805202bc0158f3f0072063c3438f31003600cc78991fd240e31dc1568ef300123d2c75985db0fd61fec104844b259e08c416d89c504c63b8410681e720e900be79885970bd2178c2f385e5004a3bcc7a38f2303ee0ac422a84c300ad00ae014802b229200bc96896ba80bf00cc057886300ce090c02f84f08073070c012858f0c6500be014803918ee45548fe90a9240e441c017801b00a25aec2ed81f514361fa49aa827b24160cec83e402b8052006c0158087015e00e405486870bce08f40b4809502e247f4903979718ee0ab484d8015099a3e9422c9115001a072c09080c31fe641c49668a1b26aa1f9410b83490516243c07f94590619025601c80af000a02a2043c155003600a496892210856170c057852500a204847fc80a925c24b1434381e71fb61a947e8939b1f0e030c006402b82d2042401587a1057500ae0b48109005202bc00d84ff02f2015412184d7099a11149b791711efe423c8fe802b01a100a6014804d82c606ec02681bd1e710136bcb8243045607cc910402ba16616e410c88fe805300ac166801b018a4d9c166808500aa3ce48b3915d02ba014489680b300521a248b2892d09224d1c857809f097602048b4402b80560ebc0268060805744b4bcb84bb010a02a43998f390036437c02887470e9a45a48b386ad23fa0664857401b803602b481b401b810e00ac816801b2079021e043802b205a0254820812d02a23b3481781cf20790256043802b205a4d2c4e98ecd02aa40ba043c02b205a021c05a80b7205e0554766809503d640a205bc0b5010e00ac019902c816b021c015902d208204b40a88ecd26c640ba043c02b205a006c0a1402b8056021c1c8846702d207241e48ecc805700ac7668127208900ae01580870816050a043c0b7016a021a05bd04100b63d6205ac69b2081021e23382bd2082021c05a80831f16083c81783f5207902d614180b2810f119c15e90411d9a00ac017842b248e18240bf408381465ba202dc69b025100ae0ab84312089006e05a83e708020ffc76681e3205e4104706801b088a3d64a44904480370ffc82083e7205e02d421583f9206e1004766805b016e3f0c01580830946006c04387b7108a1a6c0bf40838a460ffc82083e7205e175405a842b07f240dc2008ecd00b6020c82381e3044202aca0a84a52096165c2ce92410582412434385af0e6a06140bf40b588023b341f3902f07fe41041fc80b5206d02de1fc903707ce40bc1ff9041016a10ac1f3902f07fe41042ea83f9206e41142d686950eca05fc80f8847110e06340e1892b205102d69be901f0eca1a5482240ad841640f2026c04d0189) (ReplayFast.packedGroup 6 0x352009c003015e004c06a80a3000a02cc00d801504c2033c48b8ae8802b028c00a801b815e0c1200ac015000a0cc4051803d000602bc00980d5002a0014059960b027214fc0c38b4306aa294449c977f10321af405287d30d8254aa00ac003015e004c06a800501662ee45cd8919166a098412c8ae7122e2c72009c0050023000c097400981462b02002c09916aa000c04c800916c600140ff801116be1bd405991b711961f4c5ab80a315720c9c01a8202802300640028101015e07fc04c8b550017009c0068ec9225900160238005023a0032004c005247a07fc002809929f22d7c5ab802116c200c4005400581320012003d36b0021001600381ff000a2d8c1b9800916be02bc13e802500962d5401390c680132cec399800703fe04440048b6101e2503c00d8b2505f20c1c4ef8ab88013001c0ff8b3b0df204440218b56800f00145b189ad16be001c11680ab04ba2d840518ab92c162d5a003c00516c6000c4d68b5f0166035c5ab802116c20f3400540058006001405780b301322d5432d8559167600240128013298a001a009cb57164a03e405181051fc5001e0018b550ab20d74059865b000d002e0518ab8801300641ae8265000f2d843c688cb0fa6028c55c94d516ad001600180b301322d5432d855916760d743c688cd0f52001402381ff2c522d5a002c003167602cc5af80d70249000e03180990032028c001800715822e6c5ab832f000a509c9cf801f0d9e1bc41bd85f9005100160018005173a001c5cd80a3158259f4596853f16ae00540428b9f008a12b45a180a5030e0b9406a801d2e9e04da002c0190146000c042815f001a00145608b570116136c08e939f1686013c5cf40058006001c5cd4003809a00b4004803300b2016c04280050016148c2118057089600e400c809b0d0a000c08e96d2801702141464005800a0144110804d0066016402d819d005d001600c8005056e0144110804d005a0024019805900b606740518007010a148c01c94592456290c214800b0026040c046814701ee5294078805f00d22b2a028c02d0012021414f404d805a0024042808b053d00b6019805926760214026400980665cfc004920700664884b9f9759005a041c9b78007010a035402980b8806700cc02882832fc901460198071267617b40b7404d80a20132019c03326de019c00a91fd03e100ce042803280cf02140bc4003800e000a015c0af0055019605782a08003005400040638502005202fd5810029016e30e801480b3184400a4057861a0052016d6a50029007e00c80f3247a005400f861d01160282003c019000e00b2028cd430019013e197804e808b0cc40278b9e8087038c180883a807b2b04565823910760d4c1ac86f104ce2b32016c0af02da0094016800d007a1d6c27280a680830a24006402d8c4e0052015c0250eb9005604c801500530214354401d82ae03545ab8b9d01922e7a00ac015003a261c1218075005a0fcc30d860f02da00a4042822b06de0524073802b05fa4b7438e8325143d00ae016801507e6437a00ec02d002a0fdc1f9816d014600a4042836f038e0a64b048143034200b400a83f3005205b41fb808506de071c14c960902860bf41f48042802b00b430d8029007218ec015823f04820dbc307819d02da028c042804105fa0bfc143829104fe03c414a86bb03fe00740a4801501890076016816d00525324951801d00ed0106014802b00720904016836f21be02ac0a481ff005a05b401494c9003608dc0754039810a1a92015c02d00a202ac0ff802925460dbc0e3810d0c36183c0ce816d01460014a64808501d200ac08d81d1008201148c980d504b60c9c01c4045805a05b417f80448083028c042824f01e20104b7a8105027e3f42020c02d015607fc051824f01e20102028c08508720012025cec91192071a022c6e900b1010e042822502ad010606380af0052532417f810501aa055c0a6813f2d1500f601280af244225443ae40298132028c014802d02da00f403f8043015607fc022819710fa1f340208b9a808b2ae45b18b0d16be2d5c1af93df01ee57fc4664043805a05b401480a3003202140af8043008a0c9a01ec02d0052028c01e8045010a05b400c815f064e010a022c0a3032e00a443e87cd065e0ddc40b917d173e2c549e68004807b00b40b68029014600f4021cb5f15922e6c43e87cc807b00a401680ab007a04340ff8111014602140208ab916c62c345ab8b3b0a7203dc1af894d06d60cdc2fc81c707220812020c87d084e1e1c0cb403d805a02ac0ff816d0052028c01c8041007a065a020cb63161a0a745ab403d99961e1c5cf403996be2b246658b9a805b024c042804d001a02bc045811d034500a604280f3273e024c026800d09b6022a00ac015228500960578025005a00e401f829b008602340358028802f005c58a4039815e009401680390077029c3f7800c8073119c0168025015e06ba01bc2af04e605d4138402d805a3b24006402d804a00dc016895f015e0b5201bc243010a124405780d9006e0bcc17a802500724ebc99d87530b161bb4b66800d010a0524119947c8073009405780850072124201bc093005b00940578037005a00e612181f304560154006816709be4daa016c49101f5009601281ff005a4bfc2fc80af1e72014406e8adc806f02bc042804c804b)) (q (ReplayFast.packedGroup 5 0x1af46124009800602cc0058acd0cb60022005c003016657f43e887d322fa2064b2f801e801300140038ac9159a531447d8ab4800b00140048003016600040ab800b14f6231440f88c30f5a001409880232cf200345a180e504c2061c56f400d800602cc0008157001629ec462881f04be008c130825915de2c8c56980491611002e5ce8005800602cc0008157001657f43ed88c514f61f4c40c825f004609840028b048017028c00180b30002055c5658a7b118a207c0038ac9029e56441308259156e2abc559800f04be2ac2003c003000e00040598157001a002c53d88c30f5a00445a195fd01462ada008c003016600040ab800d001629ec46187ad0e66097c06a825904c20dd400895fd0026028c5594013800201240518aae8023000c00080b3002e012456f400d800602cc399824f0029001e006876f000e0d54000815701462b0429e89bb01e22cb2006c003000202cc0ab811700172e74003c003000202cc399801101aa028c1278acb0f9a0d541308005819e2d340248ae88003006400982890002004c01040018002002c009800506ea0034764801b000e0594001947c800f00643b481f30226001c00197b102b5006e001800d1d92002c01487ef00e6056ca7c8930801b000c05980050002002c4d68014800f001c01f40018016004c00d800104f20082000c0030036002c3b4801303e6009c07789ad004a000400680650e0e00b42f193070b06108c030801900f5003600c81f300e601f40154001804e006c0008073095600aa000c00b00360094032802d00025a94925800c805b4c8416740278032000c00d800b00ba009a014d39f0015009e00d801300760702010c0190081002e00180a3000a002c1ac80b3003a196c2ac964b0c9e0714194832b156a0984557825902fa538c559401d970e1f3455f400b973e00745de80050016028c56680212c162eea010cb9f159a57f41d687d30596206400fc023169d007600c8b9f00260074a628265004a028c082813f1fc500760018767000a02cc5dd801d01462b343e6830906aa097cb778b4f160e20b459c401d800a21f43e682a28017000c0ff8013000a006c005887d01621a0400e85570f1a233c3d5801f1626000c12c80b2803f000c00c81ff0aae01540f98173004e117420c852905c244da00ec0030d0202c40ff8b931642009c8949797114a23249af82e3006d002e00d81ff0026007400f800b1725007e00283590276006400181ff0aae0dbc0598173004e597c32d88cd119e215c3d580db08ba03342888153021a131a00ec01b002607fc051800b157d006e00c82890027000c0578005002602ccb66801584be) (q (ReplayFast.packedGroup 3 0x2cc16e8b54800b000c00380b3011e093c0024007800600140598009281e03c4127939f294a0414378800704be2be2003c007001602bca7c83c70002031c0ab84990aaa37ac6f68f530a26027405d880b2f65002e001800102ae02cc56482dd01a9002600481ff0146003400185550002055c20d84990a6a001c059800b0ec6597c46587d30f9257f456480af1cfd002e00180050002055c0598acd065e0b74048800b160d0026001800100f200140ab80b30012582405180cd001a106c1358acd05ba093c583400d800a001c0008157171e2e4c55f94c506b2275c595400980122d0405183550039002605180088017) (ReplayFast.packedGroup 1 0x264001800102ae00140038b610166028c55c8227000a03dc5ab4007a81e001455c824f15e6000c002800102ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33954 : (runProg 6 (evenMask 217) (s33954,get4 s33954 0) p33954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h44 h64 h72 h76 h79 h80 h103 h106 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7270,(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4520,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,Z5164,Z1859,Z1859⟩,⟨Z2649,Z6260,Z2649,Z2649⟩⟩,⟨⟨(R u12 Z150 12),Z3793,(R (R Z7547 u44 44) u118 118),(R u12 Z150 12)⟩,⟨(R Z1330 u28 28),Z4686,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2054 u8 8),Z5455,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R Z2837 u103 103),(R (R (R Z6651 u44 44) u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4014 u8 8) u72 72),(R Z7743 u118 118),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z4809 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u76 76),Z5624,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3018,(R Z6835 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z922,Z4310,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4873 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u128 128),(R Z5836 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7028 u118 118),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7323,(R u65 Z31 65)⟩,⟨(R (R Z1143 u88 88) u118 118),Z4551,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1894,Z5330,Z1894,Z1894⟩,⟨Z2669,(R Z6432 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),Z3850,(R (R Z7604 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1353,Z4724,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5497,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z6717,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4036 u8 8) u72 72),Z7773,(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5679,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,Z6854,Z3043,Z3043⟩⟩,⟨⟨Z959,Z4360,Z959,Z959⟩,⟨Z1750,(R (R Z4889 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z5976,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,(R (R Z7106 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R (R Z7387 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1193,Z4608,Z1193,Z1193⟩,⟨Z1957,Z5380,Z1957,Z1957⟩,⟨(R Z2731 u118 118),(R Z6544 u44 44),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R Z7695 u28 28),(R Z294 u72 72)⟩,⟨Z1391,(R (R (R Z4761 u8 8) u72 72) u106 106),Z1391,Z1391⟩,⟨Z2206,(R Z5543 u103 103),Z2206,Z2206⟩,⟨Z2949,(R Z6759 u118 118),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z711 80),Z4146,(R Z7801 u44 44),(R u80 Z711 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3081,(R Z6875 u118 118),Z3081,Z3081⟩⟩,⟨⟨Z988,Z4427,Z988,Z988⟩,⟨Z1801,Z5076,Z1801,Z1801⟩,⟨(R u113 Z2550 113),Z6064,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z7180,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R Z7513 u28 28),(R u1 Z101 1)⟩,⟨(R u24 Z1219 24),(R Z4648 u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2001,Z5414,Z2001,Z2001⟩,⟨Z2801,Z6596,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3988 u8 8) u72 72),(R (R Z7718 u28 28) u118 118),(R u1 Z414 1)⟩,⟨Z1412,(R (R Z4793 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2231,Z5583,Z2231,Z2231⟩,⟨Z2987,(R (R Z6805 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4262,(R (R Z7824 u44 44) u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),(R Z5792 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6950,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1024,Z4470,Z1024,Z1024⟩,⟨Z1834,Z5125,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6160,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3491,(R Z7240 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4527 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,(R Z5171 u103 103),Z1863,Z1863⟩,⟨Z2653,Z6280,Z2653,Z2653⟩⟩,⟨⟨Z177,Z3800,(R (R (R Z7551 u44 44) u64 64) u128 128),Z177⟩,⟨Z1337,Z4702,Z1337,Z1337⟩,⟨Z2068,Z5463,Z2068,Z2068⟩,⟨Z2841,Z6664,Z2841,Z2841⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z7748 u44 44),(R Z510 u106 106)⟩,⟨(R u29 Z1473 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R Z5634 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3028,Z6840,Z3028,Z3028⟩⟩,⟨⟨Z926,Z4322,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5847 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3233 u64 64),Z7054,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4573,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z1920 u103 103),Z5350,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2673,(R (R Z6448 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z256,Z3857,(R (R Z7611 u64 64) u128 128),Z256⟩,⟨Z1357,Z4730,Z1357,Z1357⟩,⟨Z2145,Z5519,Z2145,Z2145⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),Z6734,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4043 u8 8) u72 72),(R Z7778 u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1500,(R (R Z4829 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5718 u106 106),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3047,(R Z6858 u118 118),Z3047,Z3047⟩⟩,⟨⟨Z968,Z4368,Z968,Z968⟩,⟨Z1761,(R (R Z4893 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R (R Z7396 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z4620,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1972,Z5387,Z1972,Z1972⟩,⟨Z2748,Z6560,Z2748,Z2748⟩⟩,⟨⟨Z298,Z3881,(R Z7701 u28 28),Z298⟩,⟨Z1395,(R (R Z4765 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2212 u44 44),(R Z5552 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2958,Z6770,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4160 u103 103),(R (R Z7807 u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1532 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R Z5753 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3088,(R (R Z6882 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z993,(R Z4442 u106 106),Z993,Z993⟩,⟨(R Z1814 u103 103),Z5088,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6084 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3410,Z7206,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z4656 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2031,(R Z5423 u103 103),Z2031,Z2031⟩,⟨Z2807,Z6608,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3996 u8 8) u72 72),(R Z7728 u28 28),(R u65 Z446 65)⟩,⟨Z1444,(R (R Z4797 u8 8) u72 72),Z1444,Z1444⟩,⟨Z2237,(R Z5590 u103 103),Z2237,Z2237⟩,⟨(R Z2995 u106 106),Z6810,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4277,(R (R (R Z7832 u44 44) u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5801 u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6987 u28 28) u118 118),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1031,Z4478,Z1031,Z1031⟩,⟨Z1847,Z5136,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6200,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,(R Z7245 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R (R Z7286 u64 64) u118 118) u128 128),(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z4535,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1867,Z5190,Z1867,Z1867⟩,⟨Z2661,Z6388,Z2661,Z2661⟩⟩,⟨⟨(R Z191 u76 76),Z3813,(R Z7558 u118 118),(R Z191 u76 76)⟩,⟨Z1344,Z4709,Z1344,Z1344⟩,⟨(R (R Z2079 u72 72) u103 103),Z5480,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u24 Z2847 24),(R Z6680 u118 118),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4024 u8 8) u72 72) u106 106),(R (R Z7758 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z5645,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3032,Z6845,Z3032,Z3032⟩⟩,⟨⟨Z932,Z4336,Z932,Z932⟩,⟨Z1712,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z5866,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3254,Z7085,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7370 u44 44),(R u1 Z40 1)⟩,⟨(R u24 Z1154 24),Z4584,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z5362,Z1936,Z1936⟩,⟨Z2677,(R (R Z6516 u28 28) u118 118),Z2677,Z2677⟩⟩,⟨⟨(R Z270 u8 8),Z3861,(R Z7618 u118 118),(R Z270 u8 8)⟩,⟨Z1380,(R (R Z4753 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z5523,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),Z6746,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,(R (R Z4048 u8 8) u72 72),Z7785,Z671⟩,⟨(R u29 Z1504 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R (R Z5725 u103 103) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,(R (R Z6862 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z979,Z4382,Z979,Z979⟩,⟨Z1770,(R (R Z4897 u8 8) u72 72),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z6004 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z7152 u44 44),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z7492,Z87⟩,⟨(R u24 Z1203 24),(R Z4628 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1976 u118 118),(R Z5393 u103 103),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2752,(R (R Z6568 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3885,(R Z7706 u28 28),(R (R Z321 u8 8) u15 15)⟩,⟨Z1402,(R (R Z4785 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2219,Z5558,Z2219,Z2219⟩,⟨Z2967,(R Z6795 u28 28),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4171,(R (R Z7814 u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1536 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2384 45),(R Z5768 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3098,(R Z6906 u28 28),Z3098,Z3098⟩⟩,⟨⟨(R u24 Z1001 24),Z4451,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1819,Z5102,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6120,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3451,(R (R Z7214 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R (R Z7530 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R Z4666 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2036,Z5432,Z2036,Z2036⟩,⟨Z2818,Z6624,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4002 u8 8) u72 72),Z7733,(R u12 Z460 12)⟩,⟨Z1452,(R (R Z4801 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2241,(R Z5600 u103 103),Z2241,Z2241⟩,⟨Z2999,Z6815,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4294,(R (R Z7842 u64 64) u128 128),Z894⟩,⟨(R u93 Z1594 93),(R (R Z4865 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5814,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3176,(R Z7011 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z1038 u88 88),Z4500,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z5146,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6212,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R Z7250 u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7311,(R u65 Z27 65)⟩,⟨Z1114,Z4544,Z1114,Z1114⟩,⟨Z1871,(R Z5320 u106 106),Z1871,Z1871⟩,⟨Z2665,Z6416,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7590 u44 44),(R u1 Z200 1)⟩,⟨Z1348,Z4716,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R Z5487 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2856 24),(R (R Z6700 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4030 u8 8) u72 72),(R Z7769 u44 44),(R u79 Z555 79)⟩,⟨(R u93 Z1488 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z6850,Z3037,Z3037⟩⟩,⟨⟨Z941,Z4350,Z941,Z941⟩,⟨Z1733,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z5956,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u128 128),Z7091,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7377 u44 44),(R u1 Z44 1)⟩,⟨Z1174,(R Z4594 u106 106),Z1174,Z1174⟩,⟨Z1945,(R Z5375 u106 106),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6533,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z3868,(R Z7688 u28 28),Z290⟩,⟨(R Z1384 u28 28),(R (R Z4757 u8 8) u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2162 u44 44),Z5528,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2939 113),(R Z6753 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4138,(R (R Z7795 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R Z5735 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R (R Z6868 u44 44) u64 64) u128 128),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z983,Z4414,Z983,Z983⟩,⟨Z1789,(R (R Z4901 u8 8) u72 72),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R (R Z7162 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7497,(R u1 Z91 1)⟩,⟨(R u24 Z1210 24),(R Z4640 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1987,(R Z5400 u106 106),Z1987,Z1987⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3978 u8 8) u72 72),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1408,(R (R Z4789 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2224,(R Z5570 u106 106),Z2224,Z2224⟩,⟨Z2976,Z6800,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4184,(R Z7819 u44 44),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2396 45),Z5784,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3102,(R (R Z6931 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z1017,Z4464,Z1017,Z1017⟩,⟨Z1825,Z5111,Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R Z6144 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,Z7225,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7536,(R u65 Z129 65)⟩,⟨Z1304,Z4676,Z1304,Z1304⟩,⟨Z2044,Z5442,Z2044,Z2044⟩,⟨Z2831,(R Z6640 u44 44),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4007 u8 8) u72 72),Z7739,(R u12 Z475 12)⟩,⟨(R Z1462 u76 76),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2285,(R Z5618 u106 106),Z2285,Z2285⟩,⟨Z3009,(R Z6831 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z907,Z4302,Z907,Z907⟩,⟨(R u80 Z1638 80),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2470 80),(R (R Z5822 u103 103) u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3182 u64 64),(R (R Z7017 u44 44) u118 118),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4508,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1855,(R Z5158 u106 106),Z1855,Z1855⟩,⟨Z2628,(R (R Z6231 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3546,(R (R Z7264 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R (R Z7271 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R Z4523 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R (R Z5165 u103 103) u106 106),Z1860,Z1860⟩,⟨Z2650,(R Z6268 u44 44),Z2650,Z2650⟩⟩,⟨⟨(R u12 Z156 12),Z3794,(R Z7548 u44 44),(R u12 Z156 12)⟩,⟨(R Z1333 u28 28),Z4690,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2055 u8 8),(R Z5456 u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2838 u103 103),(R (R (R Z6652 u44 44) u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4016 u8 8) u72 72),Z7744,(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1469 29),(R (R Z4810 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5629 u103 103),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3019,(R Z6837 u28 28),Z3019,Z3019⟩⟩,⟨⟨Z923,Z4314,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4874 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R Z5837 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3209 u118 118),(R (R (R Z7030 u64 64) u118 118) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7330,(R u65 Z32 65)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4552,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R u109 Z1905 109),(R Z5333 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,Z6436,Z2670,Z2670⟩⟩,⟨⟨(R Z244 u77 77),Z3854,Z7606,(R Z244 u77 77)⟩,⟨Z1354,Z4726,Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z5503,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u88 88) u118 118),Z6721,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4038 u8 8) u72 72),Z7774,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1495 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R (R Z5680 u103 103) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R (R Z6855 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z960,Z4362,Z960,Z960⟩,⟨Z1751,(R (R Z4890 u8 8) u72 72),Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R Z7130 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R Z7389 u118 118),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z4612,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5381,Z1963,Z1963⟩,⟨Z2736,Z6548,Z2736,Z2736⟩⟩,⟨⟨(R Z295 u72 72),Z3878,(R (R (R Z7696 u28 28) u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1392,(R (R Z4762 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2209,Z5547,Z2209,Z2209⟩,⟨Z2952,Z6760,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z712 80),Z4148,(R (R (R Z7802 u44 44) u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z5747,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3082,(R (R (R Z6877 u64 64) u118 118) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z989,Z4428,Z989,Z989⟩,⟨Z1811,Z5078,Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6068,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R (R Z7187 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R (R Z7515 u28 28) u44 44),(R u1 Z102 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4650 u106 106),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2002,Z5416,Z2002,Z2002⟩,⟨Z2802,(R (R Z6599 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z429,(R (R Z3990 u8 8) u72 72),(R Z7719 u28 28),Z429⟩,⟨Z1440,(R (R Z4794 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2232,Z5584,Z2232,Z2232⟩,⟨Z2990,(R Z6807 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4266,(R (R (R (R Z7826 u44 44) u64 64) u118 118) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5796 u106 106),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6952 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1025,Z4471,Z1025,Z1025⟩,⟨Z1837,Z5126,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,(R (R Z7241 u28 28) u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7278 u118 118),(R u65 Z20 65)⟩,⟨Z1091,(R Z4528 u106 106),Z1091,Z1091⟩,⟨Z1864,(R Z5174 u106 106),Z1864,Z1864⟩,⟨Z2654,Z6284,Z2654,Z2654⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3803,(R Z7552 u118 118),(R (R Z188 u72 72) u76 76)⟩,⟨Z1341,Z4703,Z1341,Z1341⟩,⟨Z2070,Z5464,Z2070,Z2070⟩,⟨Z2843,Z6668,Z2843,Z2843⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R Z7749 u44 44) u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1475 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R Z5635 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3029,(R Z6841 u44 44),Z3029,Z3029⟩⟩,⟨⟨Z927,Z4326,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5849 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3234 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7354,(R u1 Z37 1)⟩,⟨Z1148,Z4576,Z1148,Z1148⟩,⟨Z1924,Z5354,Z1924,Z1924⟩,⟨Z2674,(R Z6496 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z265,Z3858,(R Z7612 u44 44),Z265⟩,⟨Z1358,Z4731,Z1358,Z1358⟩,⟨Z2146,Z5520,Z2146,Z2146⟩,⟨Z2893,Z6735,Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z4044 u8 8) u72 72),(R Z7780 u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1501 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5719,Z2329,Z2329⟩,⟨Z3048,Z6859,Z3048,Z3048⟩⟩,⟨⟨Z969,Z4370,Z969,Z969⟩,⟨(R Z1762 u106 106),(R (R Z4894 u8 8) u72 72),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2522,Z5993,Z2522,Z2522⟩,⟨Z3335,(R (R Z7144 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R (R Z7397 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R (R Z4622 u103 103) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u118 118),Z5388,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2749,Z6564,Z2749,Z2749⟩⟩,⟨⟨(R Z299 u72 72),Z3882,(R Z7703 u28 28),(R Z299 u72 72)⟩,⟨Z1396,(R (R Z4766 u8 8) u72 72),Z1396,Z1396⟩,⟨(R Z2214 u44 44),Z5555,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2959,(R Z6774 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4162 u106 106),(R Z7808 u118 118),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1533 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z5757,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3092,(R (R Z6883 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u24 Z995 24),(R Z4444 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1815,Z5091,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6088,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R Z7208 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,Z7522,(R u65 Z116 65)⟩,⟨Z1278,(R Z4658 u106 106),Z1278,Z1278⟩,⟨Z2032,Z5427,Z2032,Z2032⟩,⟨Z2809,(R Z6612 u118 118),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3998 u8 8) u72 72),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1446,(R (R Z4798 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2238,(R Z5591 u106 106),Z2238,Z2238⟩,⟨(R Z2996 u106 106),(R Z6811 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4278,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4862 u8 8) u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5805,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1035,(R Z4486 u106 106),Z1035,Z1035⟩,⟨Z1848,Z5138,Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R Z6205 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3501,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7289 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),Z4538,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1868,Z5192,Z1868,Z1868⟩,⟨Z2662,(R (R Z6400 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3816,(R Z7580 u28 28),(R (R Z192 u72 72) u76 76)⟩,⟨Z1345,Z4710,Z1345,Z1345⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5482 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u24 Z2850 24),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4026 u8 8) u72 72),(R (R (R Z7762 u64 64) u118 118) u128 128),(R u79 Z550 79)⟩,⟨(R u93 Z1484 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z5647,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,(R (R Z6847 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z933,(R Z4338 u103 103),Z933,Z933⟩,⟨Z1723,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z5869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3258 u128 128),Z7086,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7372 u118 118),(R u1 Z41 1)⟩,⟨(R u24 Z1155 24),Z4586,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,Z5364,Z1937,Z1937⟩,⟨Z2678,(R Z6520 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z281,Z3863,(R (R Z7622 u64 64) u128 128),Z281⟩,⟨(R Z1381 u28 28),(R (R Z4754 u8 8) u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2158 u44 44),(R Z5524 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4130,(R (R Z7786 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z5729 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3052,(R Z6863 u44 44),Z3052,Z3052⟩⟩,⟨⟨Z980,Z4406,Z980,Z980⟩,⟨Z1773,(R (R Z4898 u8 8) u72 72),Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6008,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R (R Z7153 u44 44) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3715,(R Z7494 u44 44),Z88⟩,⟨(R u24 Z1205 24),(R Z4633 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1978,(R Z5394 u103 103),Z1978,Z1978⟩,⟨Z2754,Z6572,Z2754,Z2754⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z3886,(R (R Z7707 u28 28) u118 118),(R (R Z322 u8 8) u15 15)⟩,⟨Z1404,(R (R Z4786 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2220,(R Z5562 u103 103),Z2220,Z2220⟩,⟨Z2968,Z6796,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4176,(R (R Z7816 u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1553,(R (R Z4850 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R Z5770 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3099 u128 128),(R Z6910 u44 44),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4458,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z5103,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6132,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3452,Z7219,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7532 u44 44),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R Z4668 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z5434,Z2038,Z2038⟩,⟨Z2820,(R (R Z6628 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4004 u8 8) u72 72),(R Z7734 u44 44),(R u12 Z470 12)⟩,⟨Z1454,(R (R Z4802 u8 8) u72 72),Z1454,Z1454⟩,⟨Z2273,(R Z5601 u106 106),Z2273,Z2273⟩,⟨Z3000,(R (R Z6817 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z904,Z4296,(R (R (R Z7847 u64 64) u118 118) u128 128),Z904⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z4866 u8 8) u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5815,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3179 u64 64),Z7012,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1039,Z4502,Z1039,Z1039⟩,⟨Z1852,Z5147,Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z6216 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R (R Z7256 u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z7314,(R u65 Z28 65)⟩,⟨Z1127,Z4546,Z1127,Z1127⟩,⟨(R u45 Z1873 45),Z5323,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2666,Z6420,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R (R Z7596 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1349,Z4718,Z1349,Z1349⟩,⟨(R u45 Z2096 45),(R Z5490 u106 106),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u24 Z2859 24),Z6704,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4031 u8 8) u72 72),Z7770,(R u79 Z556 79)⟩,⟨(R u93 Z1489 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5670,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R Z6851 u118 118),Z3038,Z3038⟩⟩,⟨⟨Z953,Z4354,Z953,Z953⟩,⟨Z1735,(R (R (R Z4886 u8 8) u72 72) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z5960,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,Z7092,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z7378 u44 44) u118 118),(R u1 Z45 1)⟩,⟨Z1186,(R Z4596 u106 106),Z1186,Z1186⟩,⟨Z1948,Z5376,Z1948,Z1948⟩,⟨Z2705,Z6536,Z2705,Z2705⟩⟩,⟨⟨Z291,Z3873,(R Z7689 u28 28),Z291⟩,⟨(R Z1385 u28 28),(R (R Z4758 u8 8) u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2189,Z5530,Z2189,Z2189⟩,⟨Z2942,Z6754,Z2942,Z2942⟩⟩,⟨⟨Z696,Z4140,(R (R Z7796 u64 64) u128 128),Z696⟩,⟨(R u29 Z1509 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z5736 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6869 u118 118),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z984,Z4420,Z984,Z984⟩,⟨Z1791,(R (R Z4902 u8 8) u72 72),Z1791,Z1791⟩,⟨(R u49 Z2530 49),Z6024,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R (R (R Z7166 u64 64) u118 118) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z7498,(R u1 Z92 1)⟩,⟨(R u24 Z1212 24),(R Z4643 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1996,(R Z5401 u106 106),Z1996,Z1996⟩,⟨Z2795,(R Z6584 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3979 u8 8) u72 72),(R (R Z7712 u28 28) u44 44),(R u79 Z343 79)⟩,⟨Z1409,(R (R Z4790 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2225,Z5575,Z2225,Z2225⟩,⟨Z2979,(R Z6801 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z819 80),Z4187,(R Z7821 u44 44),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z5785,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3103 u128 128),Z6946,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1018,Z4466,Z1018,Z1018⟩,⟨Z1828,Z5112,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,(R (R Z7226 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R Z7538 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1307,Z4680,Z1307,Z1307⟩,⟨Z2047,Z5444,Z2047,Z2047⟩,⟨(R Z2834 u103 103),(R Z6644 u44 44),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z478,(R (R Z4008 u8 8) u72 72),(R (R Z7740 u64 64) u128 128),Z478⟩,⟨(R Z1463 u76 76),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5621,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3011,(R (R Z6832 u28 28) u44 44),Z3011,Z3011⟩⟩,⟨⟨Z908,Z4304,Z908,Z908⟩,⟨(R u80 Z1644 80),(R (R Z4870 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2474 80),(R Z5825 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3183,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u29 Z1056 29),Z4510,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1856,Z5159,Z1856,Z1856⟩,⟨Z2637,(R (R Z6232 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3547,(R Z7265 u44 44),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z7272 u44 44),(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),(R Z4524 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1861,(R Z5169 u103 103),Z1861,Z1861⟩,⟨Z2651,Z6272,Z2651,Z2651⟩⟩,⟨⟨(R u12 Z161 12),Z3795,(R Z7549 u44 44),(R u12 Z161 12)⟩,⟨Z1335,Z4699,Z1335,Z1335⟩,⟨(R Z2056 u8 8),(R Z5457 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2839 u103 103),(R Z6656 u118 118),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4017 u8 8) u72 72) u103 103),Z7745,(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1471 29),(R (R Z4811 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R Z5631 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3023,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z924,Z4318,Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4875 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),(R Z5844 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3228,Z7039,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7345 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4556,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R u109 Z1906 109),Z5342,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2671,Z6440,Z2671,Z2671⟩⟩,⟨⟨Z247,Z3855,(R Z7607 u118 118),Z247⟩,⟨Z1355,Z4727,Z1355,Z1355⟩,⟨(R Z2133 u106 106),Z5512,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z6726 u118 118),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4040 u8 8) u72 72),(R (R Z7775 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z5684 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R Z6856 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z962,Z4364,Z962,Z962⟩,⟨(R Z1759 u106 106),(R (R Z4891 u8 8) u72 72),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2519 113),(R Z5988 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R (R Z7136 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R (R (R Z7391 u64 64) u118 118) u128 128),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z4616,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,(R Z5383 u106 106),Z1968,Z1968⟩,⟨Z2742,(R Z6552 u118 118),Z2742,Z2742⟩⟩,⟨⟨(R Z296 u72 72),Z3879,(R Z7697 u28 28),(R Z296 u72 72)⟩,⟨Z1393,(R (R Z4763 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2210 u44 44),Z5550,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2956,(R (R Z6763 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z715,Z4156,(R Z7803 u118 118),Z715⟩,⟨(R u93 Z1530 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),Z5750,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3086,Z6878,Z3086,Z3086⟩⟩,⟨⟨(R u24 Z990 24),Z4430,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1812 u103 103),Z5085,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6072,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7204 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R Z7516 u28 28),(R u1 Z103 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4652 u106 106),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2003,Z5417,Z2003,Z2003⟩,⟨Z2803,(R (R Z6600 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3992 u8 8) u72 72),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1441,(R (R Z4795 u8 8) u72 72),Z1441,Z1441⟩,⟨Z2235,Z5586,Z2235,Z2235⟩,⟨(R Z2993 u106 106),Z6808,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4274,(R (R (R Z7829 u44 44) u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z4859 u8 8) u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5798 u106 106),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6957,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1029,Z4472,Z1029,Z1029⟩,⟨Z1845,Z5129,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6184,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,(R Z7242 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7282 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1095,Z4530,Z1095,Z1095⟩,⟨Z1865,(R Z5176 u106 106),Z1865,Z1865⟩,⟨Z2659,(R (R Z6292 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3806,Z7555,(R (R Z189 u72 72) u76 76)⟩,⟨Z1342,Z4704,Z1342,Z1342⟩,⟨Z2073,(R Z5474 u106 106),Z2073,Z2073⟩,⟨(R u24 Z2844 24),(R (R Z6672 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z512,(R (R (R Z4022 u8 8) u72 72) u106 106),(R Z7750 u44 44),Z512⟩,⟨(R u29 Z1476 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),(R Z5637 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3030,Z6842,Z3030,Z3030⟩⟩,⟨⟨Z930,Z4328,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5851 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3235 u64 64),Z7082,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7361 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u24 Z1149 24),Z4578,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1930,(R Z5356 u106 106),Z1930,Z1930⟩,⟨Z2675,(R (R Z6508 u28 28) u44 44),Z2675,Z2675⟩⟩,⟨⟨Z267,Z3859,(R (R Z7613 u44 44) u118 118),Z267⟩,⟨Z1359,Z4732,Z1359,Z1359⟩,⟨Z2153,Z5521,Z2153,Z2153⟩,⟨(R u49 Z2895 49),(R Z6741 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4046 u8 8) u72 72),(R (R (R Z7781 u44 44) u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z5721,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3049,Z6860,Z3049,Z3049⟩⟩,⟨⟨Z970,Z4372,Z970,Z970⟩,⟨(R Z1763 u106 106),(R (R Z4895 u8 8) u72 72),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2523 49),Z5996,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,Z7150,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R Z7490 u28 28),(R u65 Z70 65)⟩,⟨Z1200,(R (R Z4623 u103 103) u106 106),Z1200,Z1200⟩,⟨(R Z1974 u118 118),Z5389,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,(R (R Z6565 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3883,(R (R (R Z7704 u28 28) u64 64) u128 128),Z300⟩,⟨Z1400,(R (R Z4767 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2217,Z5556,Z2217,Z2217⟩,⟨Z2962,(R (R Z6778 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4164 u106 106),(R (R (R Z7811 u64 64) u118 118) u128 128),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1534 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R Z5764 u103 103),Z2382,Z2382⟩,⟨Z3093,Z6887,Z3093,Z3093⟩⟩,⟨⟨(R u24 Z996 24),Z4446,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1817 u103 103),Z5093,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2574 u118 118),Z6096,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3433,(R Z7210 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7524 u44 44),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R Z4662 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,Z5429,Z2033,Z2033⟩,⟨Z2815,Z6616,Z2815,Z2815⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4000 u8 8) u72 72),(R (R (R Z7731 u28 28) u64 64) u128 128),(R Z455 u77 77)⟩,⟨Z1448,(R (R Z4799 u8 8) u72 72),Z1448,Z1448⟩,⟨Z2239,Z5598,Z2239,Z2239⟩,⟨(R Z2997 u106 106),Z6812,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4280,(R (R Z7839 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5806,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7004 u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1036 u88 88),Z4490,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1849,Z5139,Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R Z6207 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3503,Z7248,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7291 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u24 Z1110 24),Z4540,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1869,Z5315,Z1869,Z1869⟩,⟨Z2663,(R Z6408 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3818,(R Z7582 u28 28),(R (R Z193 u72 72) u76 76)⟩,⟨Z1346,Z4712,Z1346,Z1346⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5485 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2852,Z6692,Z2852,Z2852⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4027 u8 8) u72 72),(R (R Z7765 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1485 93),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z5652,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z6848,Z3034,Z3034⟩⟩,⟨⟨Z934,(R Z4342 u106 106),Z934,Z934⟩,⟨Z1729,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z5874,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3259 u128 128),(R Z7088 u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7374,(R u1 Z42 1)⟩,⟨(R u24 Z1158 24),Z4588,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z5373,Z1940,Z1940⟩,⟨Z2679,(R Z6528 u28 28),Z2679,Z2679⟩⟩,⟨⟨Z282,Z3864,(R (R Z7629 u64 64) u128 128),Z282⟩,⟨(R Z1382 u28 28),(R (R Z4755 u8 8) u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2159 u44 44),(R Z5525 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),Z6750,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4132,(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z693 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z4835 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R Z5730 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3054,(R (R Z6864 u44 44) u118 118),Z3054,Z3054⟩⟩,⟨⟨Z981,Z4407,Z981,Z981⟩,⟨Z1774,(R (R Z4899 u8 8) u72 72),Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R Z6012 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z7154 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,Z7495,(R u1 Z89 1)⟩,⟨(R u24 Z1206 24),(R Z4636 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1983,(R Z5396 u103 103),Z1983,Z1983⟩,⟨Z2755,(R Z6573 u44 44),Z2755,Z2755⟩⟩,⟨⟨(R Z323 u8 8),Z3958,(R Z7708 u28 28),(R Z323 u8 8)⟩,⟨Z1406,(R (R Z4787 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2222,(R Z5564 u103 103),Z2222,Z2222⟩,⟨Z2970,Z6797,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4180,(R (R Z7817 u64 64) u128 128),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),Z5775,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3100 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1005,Z4460,Z1005,Z1005⟩,⟨Z1822,(R Z5107 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3454,(R Z7220 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7533,(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R Z4670 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R Z5435 u103 103),Z2041,Z2041⟩,⟨Z2822,(R Z6632 u44 44),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4005 u8 8) u72 72),Z7735,(R u12 Z471 12)⟩,⟨Z1457,(R (R Z4803 u8 8) u72 72),Z1457,Z1457⟩,⟨Z2274,Z5605,Z2274,Z2274⟩,⟨Z3005,(R Z6829 u28 28),Z3005,Z3005⟩⟩,⟨⟨Z905,Z4297,(R (R (R Z7848 u64 64) u118 118) u128 128),Z905⟩,⟨Z1606,(R (R Z4867 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2466,Z5816,Z2466,Z2466⟩,⟨(R Z3180 u64 64),Z7014,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1040 u88 88),Z4504,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,Z5155,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6220,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,Z7257,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,Z7318,(R u65 Z29 65)⟩,⟨Z1138,Z4547,Z1138,Z1138⟩,⟨(R u45 Z1879 45),Z5324,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2667,(R Z6424 u44 44),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3845,Z7597,(R u65 Z227 65)⟩,⟨Z1350,Z4720,Z1350,Z1350⟩,⟨Z2107,(R Z5492 u106 106),Z2107,Z2107⟩,⟨Z2872,(R (R Z6708 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4032 u8 8) u72 72),(R Z7771 u118 118),(R u79 Z557 79)⟩,⟨(R u93 Z1490 93),(R (R Z4823 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z5677,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,Z6852,Z3041,Z3041⟩⟩,⟨⟨Z954,Z4356,Z954,Z954⟩,⟨Z1736,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z5964,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,Z7093,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1187,Z4602,Z1187,Z1187⟩,⟨Z1951,Z5378,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z6540,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3874,(R (R Z7690 u28 28) u44 44),Z292⟩,⟨Z1388,(R (R Z4759 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2203,Z5531,Z2203,Z2203⟩,⟨Z2946,Z6755,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),Z4142,(R Z7797 u44 44),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R Z5737 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6872,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z985,Z4422,Z985,Z985⟩,⟨Z1799,(R (R Z4903 u8 8) u72 72),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R (R Z7169 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R (R Z7500 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u24 Z1214 24),(R Z4644 u103 103),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1998,(R Z5402 u106 106),Z1998,Z1998⟩,⟨Z2796,Z6588,Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z7714 u28 28) u44 44),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,(R (R (R Z4791 u8 8) u72 72) u103 103),Z1410,Z1410⟩,⟨Z2229,Z5581,Z2229,Z2229⟩,⟨Z2983,Z6802,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4188,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z5787,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3104 u128 128),(R Z6948 u28 28),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1019,Z4467,Z1019,Z1019⟩,⟨Z1830,Z5113,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z6152 u118 118),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3488,(R Z7238 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R (R Z7545 u64 64) u128 128),Z139⟩,⟨Z1327,Z4682,Z1327,Z1327⟩,⟨(R Z2052 u8 8),(R Z5446 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2835,(R Z6648 u44 44),Z2835,Z2835⟩⟩,⟨⟨Z491,(R (R Z4010 u8 8) u72 72),(R Z7741 u44 44),Z491⟩,⟨(R Z1464 u76 76),(R (R Z4807 u8 8) u72 72),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5622,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3012,(R Z6833 u28 28),Z3012,Z3012⟩⟩,⟨⟨Z920,Z4306,Z920,Z920⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4871 u8 8) u72 72),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2476 80),(R Z5826 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7022 u118 118),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4511,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1857,Z5162,Z1857,Z1857⟩,⟨Z2645,Z6244,Z2645,Z2645⟩,⟨Z3559,(R Z7267 u118 118),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7273 u44 44) u118 118),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4526 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1862,(R Z5170 u103 103),Z1862,Z1862⟩,⟨Z2652,(R Z6276 u118 118),Z2652,Z2652⟩⟩,⟨⟨(R Z164 u8 8),Z3799,(R Z7550 u44 44),(R Z164 u8 8)⟩,⟨Z1336,Z4700,Z1336,Z1336⟩,⟨Z2067,Z5462,Z2067,Z2067⟩,⟨Z2840,Z6660,Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4018 u8 8) u72 72) u103 103),(R (R Z7747 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R (R Z4812 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),(R Z5633 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3026,Z6839,Z3026,Z3026⟩⟩,⟨⟨Z925,Z4320,Z925,Z925⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),(R Z5845 u106 106),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3232 u64 64),(R (R Z7052 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7351 u28 28),Z35⟩,⟨(R Z1146 u118 118),(R Z4560 u103 103),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 Z1917 109),(R Z5345 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2672,Z6444,Z2672,Z2672⟩⟩,⟨⟨Z255,Z3856,Z7610,Z255⟩,⟨Z1356,Z4728,Z1356,Z1356⟩,⟨Z2144,(R Z5514 u106 106),Z2144,Z2144⟩,⟨(R (R Z2891 u88 88) u128 128),Z6729,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4042 u8 8) u72 72),(R Z7776 u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4828 u8 8) u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),Z5715,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,Z6857,Z3046,Z3046⟩⟩,⟨⟨Z967,Z4366,Z967,Z967⟩,⟨(R Z1760 u106 106),(R (R Z4892 u8 8) u72 72),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2520 113),Z5989,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3331,(R Z7138 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R (R Z7394 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z4618,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u118 118),Z5386,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2743,Z6556,Z2743,Z2743⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R (R Z7698 u28 28) u44 44),(R Z297 u72 72)⟩,⟨Z1394,(R (R Z4764 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2211 u44 44),(R Z5551 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2957,Z6766,Z2957,Z2957⟩⟩,⟨⟨(R Z722 u77 77),(R Z4159 u103 103),Z7806,(R Z722 u77 77)⟩,⟨(R u93 Z1531 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z5752,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3087,(R (R Z6880 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z992,Z4436,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5087,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6076 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3390,Z7205,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R Z7517 u28 28) u118 118),(R u1 Z104 1)⟩,⟨Z1254,(R Z4654 u106 106),Z1254,Z1254⟩,⟨Z2030,Z5419,Z2030,Z2030⟩,⟨Z2805,(R Z6604 u44 44),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3994 u8 8) u72 72),(R (R (R (R Z7726 u28 28) u64 64) u118 118) u128 128),(R u65 Z440 65)⟩,⟨Z1443,(R (R Z4796 u8 8) u72 72),Z1443,Z1443⟩,⟨Z2236,Z5589,Z2236,Z2236⟩,⟨Z2994,Z6809,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4276,(R (R (R Z7831 u44 44) u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R Z5800 u106 106),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1030,Z4476,Z1030,Z1030⟩,⟨Z1846,(R Z5130 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6196,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,(R Z7244 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7284 u118 118),(R u65 Z22 65)⟩,⟨(R u24 Z1096 24),Z4532,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1866,(R Z5177 u106 106),Z1866,Z1866⟩,⟨Z2660,Z6352,Z2660,Z2660⟩⟩,⟨⟨(R Z190 u72 72),Z3811,(R (R Z7556 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1343,Z4707,Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),Z5479,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2846,(R Z6676 u118 118),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z4023 u8 8) u72 72) u106 106),(R (R (R Z7753 u44 44) u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u29 Z1477 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z5644,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3031,(R Z6843 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z931,Z4332,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5852 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,(R Z7084 u28 28),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7369 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u24 Z1153 24),Z4580,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1931,Z5359,Z1931,Z1931⟩,⟨Z2676,(R Z6512 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R Z269 u8 8),Z3860,(R (R (R Z7617 u44 44) u64 64) u128 128),(R Z269 u8 8)⟩,⟨Z1360,(R (R Z4752 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2156,Z5522,Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z6743 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4047 u8 8) u72 72),(R Z7782 u118 118),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z5723,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3050,Z6861,Z3050,Z3050⟩⟩,⟨⟨Z971,Z4378,Z971,Z971⟩,⟨Z1765,(R (R Z4896 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z6001 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R (R Z7151 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7491,(R u65 Z71 65)⟩,⟨(R u24 Z1202 24),(R (R Z4624 u103 103) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z1975 u118 118),(R (R Z5390 u103 103) u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2751,(R (R Z6567 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z319,Z3884,(R (R Z7705 u28 28) u44 44),Z319⟩,⟨Z1401,(R (R Z4784 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2218,Z5557,Z2218,Z2218⟩,⟨Z2965,Z6793,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4168,Z7813,(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1535 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R Z5767 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3094,Z6903,Z3094,Z3094⟩⟩,⟨⟨Z999,Z4450,Z999,Z999⟩,⟨Z1818,Z5101,Z1818,Z1818⟩,⟨Z2575,(R (R Z6100 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3434,Z7212,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z7525,(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z4664 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2035,Z5430,Z2035,Z2035⟩,⟨Z2817,Z6620,Z2817,Z2817⟩⟩,⟨⟨Z459,(R (R Z4001 u8 8) u72 72),(R (R (R Z7732 u28 28) u64 64) u128 128),Z459⟩,⟨Z1450,(R (R Z4800 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2240,Z5599,Z2240,Z2240⟩,⟨(R Z2998 u106 106),(R Z6813 u118 118),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4288 u106 106),(R (R Z7841 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z4864 u8 8) u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5812,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3158,Z7010,Z3158,Z3158⟩⟩,⟨⟨(R Z1037 u88 88),Z4498,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,(R Z5141 u106 106),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6208 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,Z7249,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7310,(R u65 Z26 65)⟩,⟨(R u24 Z1111 24),Z4543,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1870,Z5316,Z1870,Z1870⟩,⟨Z2664,Z6412,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z3823,Z7589,(R u1 Z195 1)⟩,⟨Z1347,Z4714,Z1347,Z1347⟩,⟨Z2083,(R Z5486 u103 103),Z2083,Z2083⟩,⟨(R u24 Z2853 24),Z6696,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z554,(R (R Z4028 u8 8) u72 72),(R (R Z7767 u64 64) u128 128),Z554⟩,⟨(R u93 Z1486 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,(R Z6849 u44 44),Z3035,Z3035⟩⟩,⟨⟨Z936,(R Z4344 u106 106),Z936,Z936⟩,⟨Z1730,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u128 128),Z7089,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z7376 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1167,(R Z4592 u103 103),Z1167,Z1167⟩,⟨Z1943,(R Z5374 u103 103),Z1943,Z1943⟩,⟨Z2680,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z283,Z3866,(R (R Z7631 u64 64) u128 128),Z283⟩,⟨(R Z1383 u28 28),(R (R Z4756 u8 8) u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2160 u44 44),Z5526,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2934 113),Z6751,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4136,(R (R Z7793 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z5731 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6865 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z982,Z4412,Z982,Z982⟩,⟨Z1788,(R (R Z4900 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z6016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R Z7496 u118 118),(R u1 Z90 1)⟩,⟨(R u24 Z1208 24),(R Z4639 u103 103),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1984,(R Z5399 u106 106),Z1984,Z1984⟩,⟨Z2757,(R Z6576 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z3963,(R Z7710 u28 28),(R (R Z325 u8 8) u15 15)⟩,⟨Z1407,(R (R Z4788 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2223,(R Z5565 u103 103),Z2223,Z2223⟩,⟨Z2973,(R Z6799 u44 44),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4182,(R (R Z7818 u44 44) u118 118),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z5779,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3101 u128 128),Z6918,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u24 Z1008 24),Z4462,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,(R Z5108 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6140,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3455,Z7224,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z7534 u118 118),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R Z4672 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z5441,Z2042,Z2042⟩,⟨Z2828,(R (R Z6636 u44 44) u118 118),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4006 u8 8) u72 72),Z7738,(R u12 Z472 12)⟩,⟨(R Z1460 u76 76),(R (R Z4804 u8 8) u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2276,Z5606,Z2276,Z2276⟩,⟨Z3006,(R Z6830 u28 28),Z3006,Z3006⟩⟩,⟨⟨Z906,Z4300,Z906,Z906⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2468 80),(R (R Z5820 u103 103) u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3181 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1041 u88 88),Z4506,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,(R Z5157 u103 103),Z1854,Z1854⟩,⟨Z2626,(R (R Z6229 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3545,(R Z7258 u44 44),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7319 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),Z4548,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),Z5326,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2668,Z6428,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7603,(R u65 Z232 65)⟩,⟨Z1351,Z4722,Z1351,Z1351⟩,⟨(R u109 Z2121 109),(R Z5493 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6712 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4034 u8 8) u72 72),Z7772,(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z5678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,Z6853,Z3042,Z3042⟩⟩,⟨⟨Z957,Z4358,Z957,Z957⟩,⟨Z1737,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z5968,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,(R (R Z7094 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7383 u118 118),(R u65 Z63 65)⟩,⟨Z1190,Z4604,Z1190,Z1190⟩,⟨Z1954,Z5379,Z1954,Z1954⟩,⟨(R u113 Z2720 113),(R Z6541 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,Z3875,(R Z7691 u28 28),Z293⟩,⟨Z1390,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1390,Z1390⟩,⟨Z2204,Z5533,Z2204,Z2204⟩,⟨Z2947,Z6756,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z710 80),Z4144,(R (R Z7798 u44 44) u118 118),(R u80 Z710 80)⟩,⟨(R u93 Z1527 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z5740,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,(R (R Z6873 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z986,Z4426,Z986,Z986⟩,⟨Z1800,Z5075,Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z6052,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3378,(R (R Z7172 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7512 u28 28),(R u1 Z100 1)⟩,⟨(R u24 Z1216 24),(R Z4647 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2000,Z5413,Z2000,Z2000⟩,⟨Z2797,Z6592,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3986 u8 8) u72 72),(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1411,(R (R (R Z4792 u8 8) u72 72) u106 106),Z1411,Z1411⟩,⟨Z2230,Z5582,Z2230,Z2230⟩,⟨Z2985,Z6803,Z2985,Z2985⟩⟩,⟨⟨Z830,Z4254,(R (R Z7823 u44 44) u118 118),Z830⟩,⟨(R u29 Z1568 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5788,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3105,Z6949,Z3105,Z3105⟩⟩,⟨⟨Z1023,Z4468,Z1023,Z1023⟩,⟨Z1831,Z5118,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z6156,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3489,(R Z7239 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7546 u44 44),Z141⟩,⟨(R Z1328 u28 28),Z4684,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2053 u8 8),Z5448,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2836 u103 103),(R (R (R Z6649 u44 44) u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,(R (R Z4012 u8 8) u72 72),Z7742,Z502⟩,⟨(R Z1465 u76 76),(R (R Z4808 u8 8) u72 72),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5623,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3016,(R (R Z6834 u28 28) u118 118),Z3016,Z3016⟩⟩,⟨⟨Z921,Z4308,Z921,Z921⟩,⟨Z1659,(R (R Z4872 u8 8) u72 72),Z1659,Z1659⟩,⟨(R u80 Z2479 80),(R Z5835 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z1065,Z4512,Z1065,Z1065⟩,⟨Z1858,Z5163,Z1858,Z1858⟩,⟨Z2646,Z6256,Z2646,Z2646⟩,⟨Z3564,Z7269,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33954 ok33954)
