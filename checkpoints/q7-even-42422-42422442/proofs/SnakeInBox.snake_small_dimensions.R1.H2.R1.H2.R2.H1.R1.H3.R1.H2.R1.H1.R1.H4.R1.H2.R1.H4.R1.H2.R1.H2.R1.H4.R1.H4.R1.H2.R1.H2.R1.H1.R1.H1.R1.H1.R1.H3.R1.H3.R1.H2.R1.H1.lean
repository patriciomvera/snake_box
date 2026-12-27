import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1103514964915290292) (lf 1343524) (lf 57349)) (node (lf 48929945346057) (lf 107212853329948) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 6641584557038233780252) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834406036) (lf 116560447045686) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7305658333200028598407) (lf 3408145) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441222253865320508) (lf 6641611579735509680158) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 778333) (lf 127552476479496) (lf 778333) (lf 778333))) (node (node (lf 95118293049477) (lf 3440961) (lf 8707908129171172032550) (lf 95118293049477)) (node (lf 1417261) (lf 756683907336044560) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 8265006128515753967656) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 118756651761676) (lf 1990885) (lf 1990885))) (node (node (lf 29139004465157) (lf 3342697) (lf 9076770962947600744504) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 6715371531134182948888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 7896071250339426730030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108407095464) (lf 9002758786880050085908) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 1335435) (lf 8658002029) (lf 129753513033766) (lf 1335435)) (node (lf 119307280490633) (lf 107212987547678) (lf 119307280490633) (lf 119307280490633)) (node (lf 417835) (lf 7084333436405832597532) (lf 417835) (lf 417835)) (node (lf 135804250415315) (lf 8265096213702441074752) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 110510650499207) (lf 3490077) (lf 9002758795676143108132) (lf 110510650499207)) (node (lf 88859811120685952352403462) (lf 116553870327875) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 819741998700740638) (lf 1614019) (lf 1614019)) (node (lf 794717) (lf 9002758780282980319240) (lf 794717) (lf 794717))) (node (node (lf 43432789794823) (lf 3244363) (lf 130855037943876) (lf 43432789794823)) (node (lf 1062952877763674276) (lf 810727102864588816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 7895990184446622285868) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 9003074034455920082956) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626117) (lf 3391869) (lf 8560262135479863541828) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7895990173451506008088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 7896161322331974303790) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315497005) (lf 7674737328758622568468) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 9463472261) (lf 135255903944894) (lf 118759604551736) (lf 9463472261)) (node (lf 103364630315148) (lf 11544059948) (lf 103364630315148) (lf 103364630315148)) (node (lf 499765) (lf 7896026204447548293148) (lf 499765) (lf 499765)) (node (lf 9076798001593970114710) (lf 14227767372) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 8560181053094384680996) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 15033172003) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 1008893184392658974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6376054863) (lf 8707691939896383438856) (lf 6376054863) (lf 6376054863))) (node (node (lf 1187857) (lf 3359063) (lf 140751448047696) (lf 1187857)) (node (lf 131403384938639) (lf 8265042144118633463824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447049751) (lf 954870333050617872) (lf 9445777909713082318918) (lf 47832447049751)) (node (lf 105015777091751) (lf 105563317338136) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 8265042163909842763828) (lf 14295916691) (lf 14295916691)) (node (lf 8657952873) (lf 134150485868566) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 129755660517446) (lf 1543626759)) (node (lf 999903581552427150) (lf 12080144436) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 10469605404) (lf 4228309023) (lf 4228309023)) (node (lf 12691792317210304249880) (lf 81372987424776) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 24740957888523) (lf 3424565) (lf 8560118003799113007142) (lf 24740957888523)) (node (lf 828755251310133384) (lf 6641530507245635469328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 6715398561528040243240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 8560262102494514708488) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 114358941237388) (lf 3375457) (lf 140753863966836) (lf 114358941237388)) (node (lf 16308953267) (lf 702645109988229144) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947140) (lf 6715425586424339398702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1212436) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782145171) (lf 954852741401444376) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 123155503644696) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 864791189248278582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 135249997512726) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 548871) (lf 65427854778423) (lf 114360215797796) (lf 548871)) (node (lf 48932092846101) (lf 10469269532) (lf 48932092846101) (lf 48932092846101)) (node (lf 101716973658265) (lf 8264898035527627112476) (lf 101716973658265) (lf 101716973658265)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367))) (node (node (lf 40133315338247) (lf 3178773) (lf 134156257230956) (lf 40133315338247)) (node (lf 125906229436549) (lf 13422362691) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 7895990176750040891422) (lf 141300197728441) (lf 141300197728441)) (node (lf 680011) (lf 135249057988616) (lf 680011) (lf 680011))) (node (node (lf 774704907479523466) (lf 3547567) (lf 114361557975096) (lf 774704907479523466)) (node (lf 11068532857727317475340) (lf 92368640737296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852041) (lf 8265042157312772997160) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990887) (lf 91268860657676) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657363) (lf 3457393) (lf 7674737355146901635140) (lf 86321931657363)) (node (lf 101716973740181) (lf 6715389545532692463640) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 7822320302841473335342) (lf 5436465229) (lf 5436465229)) (node (lf 15906726059) (lf 118757188632596) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 7158066364012550996100) (lf 1711438234393477180) (lf 1605700) (lf 7158066364012550996100)) (node (lf 972861642219094152) (lf 10940039198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 7895990175650529263644) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 123158187999296) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 84122371432581) (lf 3440927) (lf 118758262374436) (lf 84122371432581)) (node (lf 100616656707719) (lf 639011) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 864777994974527518) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 114358336749576) (lf 6241820701) (lf 6241820701))) (node (node (lf 96216999387275) (lf 3490125) (lf 114362497499206) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 7084369458605781860368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 810742496027377708) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 82472901722126) (lf 7315693605) (lf 7315693605))) (node (node (lf 6641530511650192507012) (lf 3506557) (lf 9003074065242245660740) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 7379508360984463310872) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 7084369478396991160372) (lf 5436416017) (lf 5436416017)) (node (lf 15906717868) (lf 9002983966861419020308) (lf 15906717868) (lf 15906717868)))) (node (node (node (lf 10000375941) (lf 8657838145) (lf 140749837434936) (lf 10000375941)) (node (lf 990895282651824268) (lf 107214061289518) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 864776895597117468) (lf 12953559221) (lf 12953559221)) (node (lf 48934106603545) (lf 14227767374) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1138699) (lf 3309867) (lf 9003074047650059616292) (lf 1138699)) (node (lf 57727112224777) (lf 5756068777307456864272) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 1008893184392675358) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 8560172030501967134728) (lf 1843423) (lf 1843423))) (node (node (lf 44531361882121) (lf 3178841) (lf 134154915053656) (lf 44531361882121)) (node (lf 1071961176664260750) (lf 954842291477528592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 99740291179273090748661770) (lf 94563235102764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986815079) (lf 129751902421006) (lf 7986815079) (lf 7986815079))) (node (node (lf 84023517546408279848181766) (lf 9664225296) (lf 9002983999846767853648) (lf 84023517546408279848181766)) (node (lf 100617327796375) (lf 954846689524023320) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 963869282075770932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7315726417) (lf 7305649325995941199894) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 140750776959046) (lf 4764917767)) (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 10469621788) (lf 12953575583) (lf 12953575583)) (node (lf 123709622509769) (lf 9002677715489687502856) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 42334217707533) (lf 3424567) (lf 8560172046994641551398) (lf 42334217707533)) (node (lf 1044936279962468488) (lf 702640711807500304) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964805) (lf 6715425583125804515368) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345474265) (lf 9003056017858387312648) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10134659219) (lf 3490145) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 31339638579237) (lf 6346391613663047041048) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939107644646129676) (lf 8264952088618760306734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 114359142055956) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145159) (lf 963877532842246168) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558553) (lf 6641539521041959993372) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319301) (lf 900819986267308086) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 7969822184643240591382) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1204357) (lf 13798700558169410289718) (lf 140748495257636) (lf 1204357)) (node (lf 10330573028832560971784) (lf 774708756708950046) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495992472) (lf 6715389547731715719196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 47834326425623) (lf 963875879145537600) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 135256305746036) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 116553870311491) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441922748) (lf 7379508364282998194206) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635))) (node (node (lf 17043571204107) (lf 3260741) (lf 130854232637496) (lf 17043571204107)) (node (lf 95119232770189) (lf 7084324422609508073488) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 963862685006020648) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 127552744914956) (lf 1925315) (lf 1925315))) (node (node (lf 117108525670547) (lf 3211639) (lf 9002902928456405270596) (lf 117108525670547)) (node (lf 101716973625493) (lf 7822194189957278826520) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 954858784151928878) (lf 44535523123217) (lf 44535523123217)) (node (lf 1071986469458493610) (lf 7305739396888977145876) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483101701) (lf 17248936159) (lf 1900648) (lf 2483101701)) (node (lf 972878684850651272) (lf 13087604776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 104466222563498) (lf 7379508363183486566428) (lf 104466222563498) (lf 104466222563498)) (node (lf 118211661586583) (lf 13422411848) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110511187370117) (lf 3178789) (lf 134151425392676) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 1008922877850550356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 8265006123018195828766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 130851011411976) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3440975) (lf 130855172161606) (lf 96217938911371)) (node (lf 11142112669538808283150) (lf 100065222246416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035209) (lf 98967589650476) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 101164599672846) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957683957892) (lf 878285499884830736) (lf 9445669823322025230406) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 819738700165857304) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329702032) (lf 100067638165556) (lf 123159329702032) (lf 123159329702032)) (node (lf 7449960527) (lf 1228822) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 127556503011396) (lf 13221666949)) (node (lf 1288081174635470870) (lf 864790095440904244) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12685058205) (lf 105563585773596) (lf 12685058205) (lf 12685058205)) (node (lf 53332287332425) (lf 117661971955796) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 11476770955) (lf 3522861) (lf 114360350015526) (lf 11476770955)) (node (lf 128104447402149) (lf 6715299469142098378768) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 117658348077086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1826975) (lf 8560181037701221892104) (lf 1826975) (lf 1826975))) (node (node (lf 1225023080250834952) (lf 3342681) (lf 130857453863016) (lf 1225023080250834952)) (node (lf 3691421747) (lf 123154966773776) (lf 3691421747) (lf 3691421747)) (node (lf 44535388921869) (lf 11543347244) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927751) (lf 7674728318260832927758) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301511) (lf 878296495538143256) (lf 9003074071839315427408) (lf 87421443301511)) (node (lf 135801968320663) (lf 963853888912998424) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 963869282075787316) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657395038999380072) (lf 7674593214670058078230) (lf 1657395038999380072) (lf 1657395038999380072)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 130855843250256) (lf 11208302727)) (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 123155772080156) (lf 1564855) (lf 1564855)) (node (lf 123709622493337) (lf 90169080578056) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 8781541983078813581350) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 6346391609265000529936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 7896017203845363302440) (lf 57729796874311) (lf 57729796874311)) (node (lf 1013431976714764496) (lf 9445804897225986129928) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161207443) (lf 3195235) (lf 9076689898154307928120) (lf 14161207443)) (node (lf 64324987412517) (lf 7084261376612771282968) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523106831) (lf 819750794793762862) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047028777) (lf 134150351650836) (lf 7047028777) (lf 7047028777))) (node (node (lf 7896026202252887867526) (lf 878294296783290396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638497305) (lf 711654508132024348) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771141) (lf 100060793241654) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564533) (lf 7674728322658879438870) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1204359) (lf 16577781943) (lf 108862791794726) (lf 1204359)) (node (lf 101715094462601) (lf 864780749256523806) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 7822194192156302082076) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151126) (lf 963875879145553984) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760605869320014209030) (lf 3375389) (lf 6789149506826970382372) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 622627) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 122060556353738) (lf 6789149491433807593480) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 43433863553039) (lf 3211591) (lf 114362363281476) (lf 43433863553039)) (node (lf 130304812884133) (lf 783705505100316688) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 116559507521576) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 7969885229540465754124) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525703317) (lf 3449251) (lf 8707800059272789360708) (lf 117108525703317)) (node (lf 134702322458773) (lf 6641611576436974796824) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 954858784151945262) (lf 53331750395977) (lf 53331750395977)) (node (lf 893029) (lf 9002839851673342902292) (lf 893029) (lf 893029)))) (node (node (node (lf 4630618117) (lf 140753999085790) (lf 2015350) (lf 4630618117)) (node (lf 1279072875734867980) (lf 94568939356204) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362575901) (lf 98966515908636) (lf 4362575901) (lf 4362575901)) (node (lf 8191327264458147414166) (lf 116553870327884) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 110512261177481) (lf 3309861) (lf 8707691955289546227748) (lf 110512261177481)) (node (lf 31338833174565) (lf 14228676692) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 109961766567966) (lf 125907571875973) (lf 125907571875973)) (node (lf 1826911) (lf 7231952413996934955016) (lf 1826911) (lf 1826911))) (node (node (lf 783705509597364358) (lf 3375445) (lf 129756331606096) (lf 783705509597364358)) (node (lf 11142328850567594819598) (lf 8265006115321614434320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 7896026213243641315372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 127552879132686) (lf 16443613413) (lf 16443613413))) (node (node (lf 47830836387863) (lf 79169938022416) (lf 9002983994349209714758) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 864774696573861912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 7896071253637961613364) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 118757322850326) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 140750642741316) (lf 1006706695)) (node (lf 104464276177038) (lf 963869287243235380) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592311) (lf 109961632350236) (lf 4362592311) (lf 4362592311)) (node (lf 103971162662587912732344344) (lf 76974940848136) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 13624500363) (lf 3506479) (lf 134151559610406) (lf 13624500363)) (node (lf 101716168319113) (lf 83572547584016) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 7379472340983537303592) (lf 127008023044231) (lf 127008023044231)) (node (lf 12987084341976450695256) (lf 8560226073697495678984) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 114908697043081) (lf 3473755) (lf 134156257230956) (lf 114908697043081)) (node (lf 12282405043) (lf 6715317487938654404632) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 11543363628) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 82473304375316) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879239) (lf 83567984533528) (lf 9003074076237361938520) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 8265096191712208519192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 116560312827956) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 108861718052886) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 129756868477016) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 954868679756505152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 6641602572536254922782) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638552) (lf 107761266884616) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 95118293049483) (lf 3522875) (lf 8781587019075087368230) (lf 95118293049483)) (node (lf 11745452171) (lf 86871082516496) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 819747496258879528) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214430691536) (lf 1146892) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 29139004465171) (lf 3178857) (lf 8781587028970692018232) (lf 29139004465171)) (node (lf 64325255864341) (lf 8264852997332330070040) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 100067235512366) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108541542600) (lf 8560027921910960783380) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13745439023113) (lf 900805692213452828) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 8264852999531353325596) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206549) (lf 954863182198456374) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 8560181045397803286550) (lf 134705544077493) (lf 134705544077493)))))) (node (node (node (node (node (lf 155653) (lf 134705476960436) (lf 101166076067876) (lf 155653)) (node (lf 48932092846103) (lf 954852741669879836) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107875993) (lf 756690504405811228) (lf 101717107875993) (lf 101717107875993)) (node (lf 9002984002601856041108) (lf 8265105215404137693238) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 1122313) (lf 3457297) (lf 130857453863016) (lf 1122313)) (node (lf 125906229469349) (lf 109964249628744) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441222253865320504) (lf 783713201681711134) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 761931) (lf 129751499767816) (lf 761931) (lf 761931))) (node (node (lf 6346382602072256233604) (lf 3473729) (lf 9003056034351061729318) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 756683907470262288) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 105564391079976) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163))) (node (node (lf 46732801187861) (lf 3285391) (lf 8707908139066776682552) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 7084306412609045069848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 8265006131814288850990) (lf 1712209) (lf 1712209)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1597579) (lf 1711438234930479196) (lf 134151559610406) (lf 1597579)) (node (lf 119309428007061) (lf 954849988058832926) (lf 119309428007061) (lf 119309428007061)) (node (lf 1414164371881738282) (lf 783712102170083356) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441748119) (lf 116561118134336) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 92919001325703) (lf 3522845) (lf 101166076067876) (lf 92919001325703)) (node (lf 100617059377319) (lf 116561319460942) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 819741998834958366) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 101164197019656) (lf 6510321693) (lf 6510321693))) (node (node (lf 43433863667727) (lf 3375437) (lf 134153572876356) (lf 43433863667727)) (node (lf 1062944631225090188) (lf 810727102998806544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 95669054717996) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 81373390077966) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525670533) (lf 3416479) (lf 8707836088069808390212) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 95667712540696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448785) (lf 116559910174766) (lf 5436448785) (lf 5436448785)) (node (lf 15906717924) (lf 7969885233938512265236) (lf 15906717924) (lf 15906717924)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 127555697705016) (lf 10000343173)) (node (lf 120956816359564) (lf 11543273516) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094009373) (lf 8264961085922410414108) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 1008923970718318668) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793297612932) (lf 3260711) (lf 8560262117887677497380) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 15033720928) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 10603823134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 7305793433487435923464) (lf 6376054815) (lf 6376054815))) (node (node (lf 9346855575561) (lf 3408215) (lf 127557845188696) (lf 9346855575561)) (node (lf 855780147877691534) (lf 109960827043856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302231115) (lf 7896071249239915102252) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517438318590189256710) (lf 963877532305375248) (lf 8560262142076933308496) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 109963242962996) (lf 16309215443) (lf 16309215443)) (node (lf 7449944145) (lf 135249997512726) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 130855172161606) (lf 2617368583)) (node (lf 303139) (lf 13087703092) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 954848888547295260) (lf 4228243487) (lf 4228243487)) (node (lf 123709622509781) (lf 7231790284410349322248) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 24740152582149) (lf 3506485) (lf 8707691956389057855526) (lf 24740152582149)) (node (lf 1044936279962468516) (lf 6715317483540607893520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575395639430) (lf 783718699374067752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345490649) (lf 8707836055084459556872) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 114358941237384) (lf 3408225) (lf 140753998184566) (lf 114358941237384)) (node (lf 16308920467) (lf 7895909108658213191704) (lf 16308920467) (lf 16308920467)) (node (lf 100344237589254090412032012) (lf 7379508373079091216430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 101165002326036) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488007) (lf 954846689523949592) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813353) (lf 6198817663272125448220) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307530437) (lf 7896071254737473241142) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 140747555733526) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1684411689229664342) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 48932092846089) (lf 10940022812) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288604825) (lf 92369446043676) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426915254343) (lf 109964048269376) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 13745036271621) (lf 3195157) (lf 135255768875116) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 13423370312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 8264925058224903012382) (lf 106115624304824) (lf 106115624304824)) (node (lf 1558297154291384394) (lf 140746616209416) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 774704907278172292) (lf 3178821) (lf 118759604551736) (lf 774704907278172292)) (node (lf 11068532865973856059404) (lf 6420241635954756255760) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 109962437656616) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190675) (lf 3482023) (lf 7969885260326791331908) (lf 99516071190675)) (node (lf 99517816152213) (lf 7084324427007554584600) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523155985) (lf 7896107279136445759534) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943819) (lf 134150351650836) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1089541) (lf 1711431637323710524) (lf 1622086) (lf 1089541)) (node (lf 972878684850667668) (lf 10603749406) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 119311441649815) (lf 109956397891656) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 92918464454789) (lf 3473695) (lf 127554355527716) (lf 92918464454789)) (node (lf 100617059360903) (lf 639043) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 864777995108745246) (lf 46734412161093) (lf 46734412161093)) (node (lf 761933) (lf 118756383326216) (lf 761933) (lf 761933))) (node (node (lf 87420906365063) (lf 3539277) (lf 118760544075846) (lf 87420906365063)) (node (lf 1433647) (lf 819734302119346192) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 7822230229749414133804) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 82472901722126) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7969930297422576746566) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 8264952076524132401176) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223377) (lf 819754093328646196) (lf 6510223377) (lf 6510223377)) (node (lf 130307833233580) (lf 9003074038853966594068) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 11074117765) (lf 8657838145) (lf 108864805060676) (lf 11074117765)) (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 7822284264148849655836) (lf 12953559213) (lf 12953559213)) (node (lf 53332287348809) (lf 1008923970718318670) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1006739467) (lf 3375405) (lf 101166210285606) (lf 1006739467)) (node (lf 57728185999369) (lf 5829855753602429288464) (lf 57728185999369) (lf 57728185999369)) (node (lf 56630687948871) (lf 10603839518) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321375) (lf 8707745983091911983112) (lf 15101321375) (lf 15101321375))) (node (node (lf 10035389073414974177288) (lf 3211609) (lf 135254426697816) (lf 10035389073414974177288)) (node (lf 1071961176664227982) (lf 9664315408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772246155) (lf 954857684640301100) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 134149948997646) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301523) (lf 13087408144) (lf 9445705857616602398800) (lf 87421443301523)) (node (lf 135801968418983) (lf 963853888912982040) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1008905279020564532) (lf 1744981) (lf 1744981)) (node (lf 8657936465) (lf 91269531746326) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 118761215164496) (lf 4765048839)) (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 8265096193911231774748) (lf 1581247) (lf 1581247)) (node (lf 123709622509721) (lf 6124994647185017716744) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 24740957888517) (lf 3473719) (lf 7674737338654227218470) (lf 24740957888517)) (node (lf 1044936279962452104) (lf 702640711941718032) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 7084360464600666636328) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345474257) (lf 8781713103371979554824) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 12013707411) (lf 3514795) (lf 7674737348549831868472) (lf 12013707411)) (node (lf 31339638579221) (lf 6420178589958019465240) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939109294114897932) (lf 98967723868206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 118757188632596) (lf 16577781927) (lf 16577781927))) (node (node (lf 6715326495144419672198) (lf 10939990040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 6715326497336932417564) (lf 31339772715033) (lf 31339772715033)) (node (lf 117112149942421) (lf 7896107283534492270646) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019665060905138) (lf 9002839852772854530070) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1335429) (lf 16577880279) (lf 1359910) (lf 1335429)) (node (lf 84122774184073) (lf 783715955963707422) (lf 84122774184073) (lf 84122774184073)) (node (lf 833265998702641304) (lf 7084324429206577840156) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 65426780905495) (lf 1008911876090331200) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760533807327459983364) (lf 3326231) (lf 140753863966836) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 116561319460940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922744) (lf 810734799445983262) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027))) (node (node (lf 17043571204103) (lf 3293509) (lf 135252279214136) (lf 17043571204103)) (node (lf 130303739125925) (lf 774698305845559312) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1008898681950814248) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 129751768203276) (lf 1925283) (lf 1925283))) (node (node (lf 117110136283283) (lf 3252619) (lf 9445624786226239815748) (lf 117110136283283)) (node (lf 134702591025317) (lf 7895981166252251250712) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 963865983540887598) (lf 6510223439) (lf 6510223439)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630585349) (lf 17248936127) (lf 1933420) (lf 4630585349)) (node (lf 1286173) (lf 810742494416699427) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 810733700068573212) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 116561655005256) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 110512261111941) (lf 3195173) (lf 140748495257636) (lf 110512261111941)) (node (lf 8486322021408760414342) (lf 14227767331) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 105563719991326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101304989) (lf 134149546344456) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911367) (lf 3457359) (lf 140750776959046) (lf 96217938911367)) (node (lf 11142328850567594852390) (lf 864770298393133072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906121) (lf 7084369473998944649260) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 107761669537806) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309060) (lf 774698303698001936) (lf 8560262136579375169606) (lf 7822230220957885309060)) (node (lf 93694038668630720082395158) (lf 8264961083723387158552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027391120) (lf 864790089602433076) (lf 14027391120) (lf 14027391120)) (node (lf 7449731119) (lf 101165136543766) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 129755526299716) (lf 13221798021)) (node (lf 1288081174635470862) (lf 107214463926324) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12684992669) (lf 900805692481929244) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332377) (lf 123159530176596) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 13624254603) (lf 3359023) (lf 118758396592166) (lf 13624254603)) (node (lf 101716168335497) (lf 684626313432203280) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821735768159698950) (lf 123155906297886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 8707754990291166740488) (lf 1843297) (lf 1843297))) (node (node (lf 79724190736521) (lf 3359067) (lf 134155988795496) (lf 79724190736521)) (node (lf 3691405331) (lf 6346382606463792283672) (lf 3691405331) (lf 3691405331)) (node (lf 42336231399437) (lf 954857684640317484) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 8707800029585975410702) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985504407) (lf 810737553325326360) (lf 9445795929609149972560) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 1008889885857792024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1008905279020580916) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657395038999380048) (lf 8560036930209727168534) (lf 1657395038999380048) (lf 1657395038999380048)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 134154378182736) (lf 13355786375)) (node (lf 1351717) (lf 105558217089088) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 6420223629252828135454) (lf 12819226783) (lf 12819226783)) (node (lf 119311307448473) (lf 91268592222216) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 81000834017453136398098436) (lf 3391803) (lf 7969930279830390702118) (lf 81000834017453136398098436)) (node (lf 11745468587) (lf 6641539514444890226704) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 8264952085320225423400) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564942040) (lf 78074720927756) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 14161436819) (lf 3260771) (lf 7969930289725995352120) (lf 14161436819)) (node (lf 64324987412501) (lf 711652309108768792) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 819750794927980590) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282128667113555558440) (lf 140747421515796) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7896026205551489900678) (lf 810737553593761820) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953443865) (lf 711654508266242076) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311307415701) (lf 963870381587398710) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 8560172038198548529174) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335431) (lf 16577650871) (lf 114360350015526) (lf 1335431)) (node (lf 119307280507017) (lf 86866519416862) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 7895981168451274506268) (lf 499755) (lf 499755)) (node (lf 103367511405016791359471638) (lf 1008911876090347584) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 7305658340891777351716) (lf 79791760605869320014209028)) (node (lf 88859811120685952419553314) (lf 1335372) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 98966650126366) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 7305658325498614562824) (lf 1810525) (lf 1810525))) (node (node (lf 25840603750411) (lf 3260743) (lf 118760409858116) (lf 25840603750411)) (node (lf 130303739076749) (lf 783705505234534416) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 123156577386536) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 8560181039900245147660) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 3187075) (lf 8781587035567761784900) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 6715398552731947221016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 963865983540903982) (lf 5436448841) (lf 5436448841)) (node (lf 893005) (lf 7305793440084505690132) (lf 893005) (lf 893005)))) (node (node (node (lf 2483200005) (lf 140753999085758) (lf 2097280) (lf 2483200005)) (node (lf 10478164998020038557708) (lf 107213927055404) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 532541) (lf 7084369465202851627036) (lf 532541) (lf 532541)) (node (lf 9076798002144061571222) (lf 117653516173388) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110512261243017) (lf 3326245) (lf 7305793448880598712356) (lf 110512261243017)) (node (lf 22542605918217) (lf 14362632278) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 86866653708318) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510338135) (lf 7305739390291907379208) (lf 6510338135) (lf 6510338135))) (node (node (lf 783713206245908618) (lf 3391829) (lf 130855843250256) (lf 783713206245908618)) (node (lf 96218744414351) (lf 105562780467216) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 100067101294636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 129751902421006) (lf 15906676933) (lf 15906676933))) (node (node (lf 47832447000599) (lf 107212048007184) (lf 9445705852119044259910) (lf 47832447000599)) (node (lf 101717107957927) (lf 7822284261949826400280) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 7449976937) (lf 127553416003606) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1543577607) (lf 3260675) (lf 114362497499206) (lf 1543577607)) (node (lf 122056462221454) (lf 963869282075697204) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592303) (lf 85767142080540) (lf 4362592303) (lf 4362592303)) (node (lf 12691792317210438565912) (lf 78074452492296) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 909820592747806859) (lf 3522863) (lf 135251071254566) (lf 909820592747806859)) (node (lf 128105521160357) (lf 5829873768000938803216) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 774711499985092648) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 12987084341976450695248) (lf 8707800026287440527368) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 79724123619464) (lf 3490139) (lf 140753327095916) (lf 79724123619464)) (node (lf 12148170899) (lf 7084252369413516525592) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162573) (lf 116559775957036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 8559964871516177481748) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782161559) (lf 107212584878104) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 116558433779736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 117659824472116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 114359276273686) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 130856380121176) (lf 11208417415)) (node (lf 99517413531813) (lf 12885426211) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 7084324430306089467934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 977398781112287384) (lf 108860778528776) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 86321394720901) (lf 3350935) (lf 9002947947960004640806) (lf 86321394720901)) (node (lf 15772016811) (lf 6346436645261274316816) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 8264961092519480180776) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004497941) (lf 3211625) (lf 9002947957855609290808) (lf 29139004497941)) (node (lf 33538661720085) (lf 86871619387416) (lf 33538661720085) (lf 33538661720085)) (node (lf 100948774286038799349235726) (lf 864786791067549742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 128108541542568) (lf 9002749779680795328532) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 31337759301653) (lf 85767007789084) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974313) (lf 86871887822876) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704470204565) (lf 963870381587415094) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 9076734915458884042774) (lf 134706416615636) (lf 134706416615636)))))) (node (node (node (node (node (lf 155655) (lf 2023543) (lf 107763145932836) (lf 155655)) (node (lf 31337759285257) (lf 954870333855924252) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703145) (lf 756690504540028956) (lf 106115288703145) (lf 106115288703145)) (node (lf 9003002017000365523092) (lf 117659958689846) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13745036271623) (lf 3490065) (lf 134155988795496) (lf 13745036271623)) (node (lf 99517413499013) (lf 109956397858883) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441222253865304120) (lf 783713201815928862) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 778323) (lf 130851011411976) (lf 778323) (lf 778323))) (node (node (lf 702640716170477700) (lf 3506497) (lf 9003074048749571244070) (lf 702640716170477700)) (node (lf 59926403915789) (lf 7822176171160722800656) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 900812289685913640) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 6125057699778824273932) (lf 1876131) (lf 1876131))) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 8781695115361749106744) (lf 83418980732527781374738436)) (node (lf 93091568025196665124454420) (lf 8264898033328603856920) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523156041) (lf 105564793733166) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1335443) (lf 1711438234930479164) (lf 135251071254566) (lf 1335443)) (node (lf 119309428007049) (lf 963857187447791646) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 783712102304301084) (lf 1564861) (lf 1564861)) (node (lf 122610110881991) (lf 8265105220901695832128) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110511187370119) (lf 3359007) (lf 107763145932836) (lf 110511187370119)) (node (lf 96218610196615) (lf 117653516173379) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 8264961087021922041886) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 107761266884616) (lf 6241820749) (lf 6241820749))) (node (node (lf 81605370723237347941498886) (lf 3391821) (lf 135253084520516) (lf 81605370723237347941498886)) (node (lf 1062952877763674252) (lf 7822230214356251344912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912455598217) (lf 6715425585324827770924) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 6051198666989325418510) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136348821) (lf 3441021) (lf 9445705851019532632132) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 6715425574329711493144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 117659421818926) (lf 6510223433) (lf 6510223433)) (node (lf 130307833233580) (lf 8560181044298291658772) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 11074084997) (lf 1056865) (lf 129754720993336) (lf 11074084997)) (node (lf 120958896808084) (lf 13087637548) (lf 120958896808084) (lf 120958896808084)) (node (lf 499757) (lf 100066027552796) (lf 499757) (lf 499757)) (node (lf 53332287348821) (lf 14362001484) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7379454317793767399558) (lf 3309863) (lf 8707908128071660404772) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 15033172035) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276495052932) (lf 954849988058923038) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6375989279) (lf 7674728314962298044424) (lf 6375989279) (lf 6375989279))) (node (node (lf 44531361898509) (lf 3424599) (lf 129756868477016) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 954842291477512208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7181295691) (lf 105564659515436) (lf 7181295691) (lf 7181295691)) (node (lf 9003074085041038983332) (lf 118756785979406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84023517546408279848181778) (lf 1008913528579162128) (lf 8707836094666878156880) (lf 84023517546408279848181778)) (node (lf 135802102669479) (lf 109961363914776) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 98961281613876) (lf 14430134419) (lf 14430134419)) (node (lf 8657952849) (lf 140747555733526) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 134153707094086) (lf 4764852231)) (node (lf 319523) (lf 864791194952532022) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 963856087936253980) (lf 12953575607) (lf 12953575607)) (node (lf 119311441764553) (lf 7305577260705321746440) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 24740957921293) (lf 3359031) (lf 7305793449980110340134) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 7084252365015470014480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 8264925063722461151272) (lf 1646665) (lf 1646665)) (node (lf 141302345490641) (lf 9445705818034183798792) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114358941221000) (lf 3440993) (lf 7305793459875714990136) (lf 114358941221000)) (node (lf 8929043885775664726162) (lf 8264843990133075312664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827885064449117683724) (lf 810743595673223214) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 107762072190996) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532423) (lf 954870333587488792) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 6346391615862070296604) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771155) (lf 8265006136212335362102) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 7305739397988488773654) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1106053) (lf 1684411689229664310) (lf 127554355527716) (lf 1106053)) (node (lf 10330573028832560988180) (lf 10469531676) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7084382990303170461848) (lf 6420241642551826022428) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106488855) (lf 105558351380544) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 22541666230281) (lf 3277077) (lf 140753327095916) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 5235114019) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 95668115193886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827037) (lf 6125057697579801018376) (lf 1827037) (lf 1827037))) (node (node (lf 774704907479523460) (lf 3195205) (lf 127555697705016) (lf 774704907479523460)) (node (lf 90673421238057828838834188) (lf 6641602564839673528336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 1008898681950797864) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892515) (lf 108861046964236) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235091) (lf 3277173) (lf 8560181070686570725444) (lf 117108257235091)) (node (lf 103916265447589) (lf 774702703892070424) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 109962840309806) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 140747421515796) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 872488965) (lf 17249001711) (lf 1704016) (lf 872488965)) (node (lf 7969822186296669536392) (lf 13087522846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 954873077803089992) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110510650499205) (lf 3490079) (lf 129753378816036) (lf 110510650499205)) (node (lf 6715398561535624495238) (lf 1597518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 7822284265248361283614) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241755165) (lf 127552476479496) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3359055) (lf 127556637229126) (lf 96216999387271)) (node (lf 25841409253391) (lf 819734302253563920) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 7896017206044386557996) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 7674521152677973508110) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 8560226107782356140102) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 98966247473176) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 7896026217641687826484) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906668716) (lf 9076897043945958047764) (lf 15906668716) (lf 15906668716)))) (node (node (node (lf 13221601413) (lf 17248821441) (lf 114362363281476) (lf 13221601413)) (node (lf 1288063580368977934) (lf 11677491246) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559197) (lf 7896071240443822080028) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348761) (lf 14362001486) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 2885804043) (lf 3391789) (lf 107763280150566) (lf 2885804043)) (node (lf 101716168335525) (lf 6420151563962208682000) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834057990151) (lf 116558836432926) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827031) (lf 7674737322161552801800) (lf 1827031) (lf 1827031))) (node (node (lf 1225023080250851340) (lf 3277145) (lf 140751984918616) (lf 1225023080250851340)) (node (lf 8781505959233624260750) (lf 116557896908816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128656485138570) (lf 963864884029259820) (lf 128656485138570) (lf 128656485138570)) (node (lf 7047274535) (lf 140747018862606) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615582834835) (lf 734172511369134104) (lf 8707908152260916215888) (lf 100615582834835)) (node (lf 135801968418967) (lf 10201169944) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972369477) (lf 12080218164) (lf 48933972369477) (lf 48933972369477)) (node (lf 8657903697) (lf 7231871356900223533078) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 127557308317776) (lf 9597689991)) (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 116558702215196) (lf 12819292335) (lf 12819292335)) (node (lf 119311441666201) (lf 82472499068936) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 42334217674757) (lf 3211577) (lf 7969885243834116915238) (lf 42334217674757)) (node (lf 1400875) (lf 7822122127965194256400) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7379508369780556333096) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345441489) (lf 9003074032256896827400) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 14161191059) (lf 3539297) (lf 7969885253729721565240) (lf 14161191059)) (node (lf 64325255864371) (lf 6641539518842936737816) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523139599) (lf 7084369475098456277038) (lf 44535523139599) (lf 44535523139599)) (node (lf 15503777959) (lf 127553281785876) (lf 15503777959) (lf 15503777959))) (node (node (lf 7895918115861830975622) (lf 10201096216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542185) (lf 7084261378811794538524) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007239381) (lf 8265042165009354391606) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 9076626829067826954262) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597573) (lf 16577880247) (lf 101166210285606) (lf 1597573)) (node (lf 101715094462613) (lf 819744752982736926) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 774704902915325980) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038939215151174) (lf 12885524544) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 140753998184566) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 117653516156995) (lf 1368103) (lf 1368103)) (node (lf 140750441906360) (lf 810734799580200990) (lf 140750441906360) (lf 140750441906360)) (node (lf 1827019) (lf 9002749773083725561864) (lf 1827019) (lf 1827019))) (node (node (lf 25840603766799) (lf 3342661) (lf 140749837434936) (lf 25840603766799)) (node (lf 130303739125901) (lf 94567664025616) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 11274928168) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657349) (lf 3277175) (lf 7969930296323065118788) (lf 86321931657349)) (node (lf 134702591025301) (lf 8264916047727113371672) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 1008901980485681198) (lf 53331750412305) (lf 53331750412305)) (node (lf 893035) (lf 8560117993903508357140) (lf 893035) (lf 893035)))) (node (node (node (lf 1409392645) (lf 16577847519) (lf 1949806) (lf 1409392645)) (node (lf 1279072873654419468) (lf 819749701120606252) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575925) (lf 7896017197248293535772) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 117661166649416) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001391241) (lf 3227941) (lf 7305739405685070168100) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 7822320294045380313118) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997))) (node (node (lf 6420178585566483398790) (lf 3490127) (lf 118761215164496) (lf 6420178585566483398790)) (node (lf 11142328842320922066958) (lf 864770298527350800) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769540) (lf 819749695282135084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 114358739402766) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 819734300642795536) (lf 8707836089169320017990) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 100065759117336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097808) (lf 864790089736650804) (lf 15034097808) (lf 15034097808)) (node (lf 16040943791) (lf 108861718052886) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7231862348606289805445) (lf 3195139) (lf 134153572876356) (lf 7231862348606289805445)) (node (lf 10551960982613777367054) (lf 98961281540148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864795044384964764) (lf 900805692616146972) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 48933972287513) (lf 123159664394326) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 11476787339) (lf 3408175) (lf 127554489745446) (lf 11476787339)) (node (lf 128105521160359) (lf 7822104113566684741648) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 6420241649148895789096) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537232) (lf 9445624753240890982408) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 114908697059469) (lf 3391835) (lf 140753058660456) (lf 114908697059469)) (node (lf 7717969971) (lf 6420169582758764707864) (lf 7717969971) (lf 7717969971)) (node (lf 59928551710733) (lf 963864884029276204) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798663) (lf 8781587005880947834894) (lf 7986798663) (lf 7986798663))) (node (node (lf 118208171548823) (lf 819744752580083736) (lf 9076870055333542608976) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 10201186328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 12080234548) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657395038999347280) (lf 101165136543766) (lf 1657395038999347280) (lf 1657395038999347280)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 140751448047696) (lf 10134610055)) (node (lf 29140078370853) (lf 107215269232704) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564847) (lf 756691604051656734) (lf 1564847) (lf 1564847)) (node (lf 123709622395033) (lf 1114120) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 86321394720907) (lf 3473723) (lf 8560226090190170095654) (lf 86321394720907)) (node (lf 11611234443) (lf 7084261372214724771856) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 98967321215016) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214564942032) (lf 78074720927756) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 945853788350218387) (lf 3309923) (lf 8560226100085774745656) (lf 945853788350218387)) (node (lf 31339638464533) (lf 7822131139562495524888) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197556295) (lf 7896026214343152943150) (lf 61028197556295) (lf 61028197556295)) (node (lf 128108608430249) (lf 7231862348601457147924) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7896026205551422750854) (lf 864776894858919964) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511025036863824265240) (lf 7822131141761518780444) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705007206597) (lf 1008906378532192310) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 7674737329858134196246) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597575) (lf 135805189939383) (lf 118758396592166) (lf 1597575)) (node (lf 119309428007063) (lf 89620801503262) (lf 119309428007063) (lf 119309428007063)) (node (lf 516147) (lf 94568469331996) (lf 516147) (lf 516147)) (node (lf 103367511432038939215052822) (lf 12885540928) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 84122371432583) (lf 3440925) (lf 8560036937906308562980) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 622659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 7084369466302363254814) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 7674593206973476683784) (lf 6510321749) (lf 6510321749))) (node (node (lf 43432789794827) (lf 3293511) (lf 127556503011396) (lf 43432789794827)) (node (lf 130304812884109) (lf 95667175669776) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906183) (lf 783720898263105580) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 7969930265536739541004) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235077) (lf 3219847) (lf 9002947964452679057476) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 783709903146827800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535388905489) (lf 1008901980485697582) (lf 44535388905489) (lf 44535388905489)) (node (lf 892973) (lf 7674728321559367811092) (lf 892973) (lf 892973)))) (node (node (node (lf 4630683653) (lf 140753998954686) (lf 107764488110136) (lf 4630683653)) (node (lf 103914386137229) (lf 954870334929666092) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 819740899189112860) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 123151745400908) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 6198790635083801870468) (lf 3162407) (lf 8560172045895129923620) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 14362001475) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276696404162) (lf 954849988058906654) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6510338127) (lf 7674674271766769500168) (lf 6510338127) (lf 6510338127))) (node (node (lf 783713206245908614) (lf 3424597) (lf 134154378182736) (lf 783713206245908614)) (node (lf 131403384971431) (lf 900799095412162576) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 864785691555921964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836371475) (lf 79170072240144) (lf 8707908146763358076998) (lf 47830836371475)) (node (lf 101717107957911) (lf 7896071238244798824472) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 105565196386356) (lf 14430150867) (lf 14430150867)) (node (lf 8657952877) (lf 129752439291926) (lf 8657952877) (lf 8657952877)))) (node (node (node (lf 2617319431) (lf 3293443) (lf 118760544075846) (lf 2617319431)) (node (lf 122058542669974) (lf 1008905279020367907) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592287) (lf 963856087936237596) (lf 4362592287) (lf 4362592287)) (node (lf 12691760790363645214744) (lf 78074452492296) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1155085) (lf 3277107) (lf 140748629475366) (lf 1155085)) (node (lf 128104447385737) (lf 6198808649475800924176) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 8264916056523206393896) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 12987084341976450662480) (lf 8781587002582412951560) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 936828446616682632) (lf 3539291) (lf 135255903092846) (lf 936828446616682632)) (node (lf 16308936883) (lf 7379400274593406222360) (lf 16308936883) (lf 16308936883)) (node (lf 59929625468997) (lf 117659287601196) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577798375) (lf 90169885884436) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488019) (lf 83568118751256) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 8265105198911463276568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 123157382692916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 118757322850326) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 134154915053656) (lf 13355901063)) (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705601592) (lf 774706002426953758) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1008925627905540248) (lf 114358336749576) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 95117487743109) (lf 3375425) (lf 9076734924254977064998) (lf 95117487743109)) (node (lf 15771984011) (lf 6420223621556246741008) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 100066832859176) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581))) (node (node (lf 46731190542357) (lf 3260777) (lf 9076734934150581715000) (lf 46731190542357)) (node (lf 64324987297813) (lf 6420223625954293252120) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364581849158054887438) (lf 864786791201767470) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1049465172316979368) (lf 7305658332095684329492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48929945346069) (lf 107212853313564) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 6346436651858344083484) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406084) (lf 1008906378532208694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416615604) (lf 8707836062781040951318) (lf 134706416615604) (lf 134706416615604)))))) (node (node (node (node (node (lf 286727) (lf 65428660084791) (lf 108862657576996) (lf 286727)) (node (lf 48929945329673) (lf 963856087936163868) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 7822176177757792567324) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002018649834291348) (lf 123157516910646) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 22541129293831) (lf 3522833) (lf 140753058660456) (lf 22541129293831)) (node (lf 125906229502117) (lf 963880277192015939) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 7822203200455068467230) (lf 141300197744825) (lf 141300197744825)) (node (lf 778315) (lf 134149546344456) (lf 778315) (lf 778315))) (node (node (lf 774698310208405636) (lf 3522881) (lf 107764488110136) (lf 774698310208405636)) (node (lf 11068532865973856059428) (lf 8264898028930557345808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 7822320299542938452008) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 8781713129760258621496) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 92369177608216) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 900815588086579246) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726091) (lf 108861583835156) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1597587) (lf 1711438234930348092) (lf 1507384) (lf 1597587)) (node (lf 828746454143238280) (lf 963877533244899358) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 7822203199355556839452) (lf 1548467) (lf 1548467)) (node (lf 122610110881943) (lf 117660629778496) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 110512261111943) (lf 3408159) (lf 108862657576996) (lf 110512261111943)) (node (lf 127005338443943) (lf 117660831105102) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728707) (lf 100066161770526) (lf 1728707) (lf 1728707)) (node (lf 761941) (lf 108860778528776) (lf 761941) (lf 761941))) (node (node (lf 87420906365067) (lf 3457357) (lf 140750642741316) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 98965710602256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 7084360466799689891884) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 9002677718788222386190) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283269) (lf 3473789) (lf 8707908145663846449220) (lf 117110136283269)) (node (lf 1499191) (lf 7084360455804573614104) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 123156980039726) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307833233580) (lf 7969930269934786052116) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 13221568645) (lf 1056833) (lf 130854232637496) (lf 13221568645)) (node (lf 120958896808076) (lf 95668451000366) (lf 120958896808076) (lf 120958896808076)) (node (lf 499741) (lf 864776895462899740) (lf 499741) (lf 499741)) (node (lf 48934106603593) (lf 15033172044) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7379454317793767399556) (lf 3326247) (lf 9003056033251550101540) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 15033983072) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 963857187447881758) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 7969876220142187741192) (lf 15101321431) (lf 15101321431))) (node (node (lf 44531361898505) (lf 3473751) (lf 130856380121176) (lf 44531361898505)) (node (lf 1071952929991475342) (lf 9664299024) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302214667) (lf 109962706092076) (lf 5302214667) (lf 5302214667)) (node (lf 7449944167) (lf 127552879132686) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546404981246148614) (lf 10939924496) (lf 8781623070961850581072) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 83568118824984) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309182611) (lf 954862082686812212) (lf 16309182611) (lf 16309182611)) (node (lf 8657936489) (lf 6125057705276382412822) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 135253218738246) (lf 2617434119)) (node (lf 352291) (lf 954863182198366262) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 1008892084881047580) (lf 12953575599) (lf 12953575599)) (node (lf 119311441764505) (lf 7674512142180183867400) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42333143965709) (lf 3408183) (lf 7674728331454972461094) (lf 42333143965709)) (node (lf 8560118005452542083208) (lf 7379400270195359711248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453701) (lf 95668786282536) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890961617) (lf 8707908112678497615880) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1543675923) (lf 3473761) (lf 7674728341350577111096) (lf 1543675923)) (node (lf 1482805) (lf 85772107743256) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 7896017207143898185774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 108861583835156) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782210711) (lf 963853888912908312) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558569) (lf 6420178592157042720796) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311307530389) (lf 105565330604086) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 7674674279463350894614) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138821) (lf 13798700558169410289718) (lf 134151425392676) (lf 1138821)) (node (lf 10330573028832560988168) (lf 13087506460) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495992488) (lf 6641602571436743295004) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254295) (lf 954868679756578880) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40133852274697) (lf 3162391) (lf 140753461313646) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 5235114051) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 7084360459103108497438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810643) (lf 90169080578056) (lf 1810643) (lf 1810643))) (node (node (lf 1171471) (lf 3227973) (lf 129754720993336) (lf 1171471)) (node (lf 11068532865973856010252) (lf 6715389541134645952528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 11274911784) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 114358605185036) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626131) (lf 3162487) (lf 8707755023276515573828) (lf 99516339626131)) (node (lf 103916265447573) (lf 774702704026288152) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436465225) (lf 95662746730542) (lf 5436465225) (lf 5436465225)) (node (lf 15772246187) (lf 7231952420594004721684) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1409359877) (lf 17249001663) (lf 1769560) (lf 1409359877)) (node (lf 972878684850667656) (lf 11275624488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 6715425576528734748700) (lf 1466539) (lf 1466539)) (node (lf 135804116164807) (lf 13422395464) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 92919001325701) (lf 3522847) (lf 130852890460196) (lf 92919001325701)) (node (lf 8486322024707362447522) (lf 963886874261880899) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926090784102505085681668) (lf 7896071241543333707806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761885) (lf 129751499767816) (lf 761885) (lf 761885))) (node (node (lf 96217938927759) (lf 3408207) (lf 129755660517446) (lf 96217938927759)) (node (lf 61026049777679) (lf 7822239221555506102288) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 8264952087519248678956) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 1163278) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230218758660702340) (lf 116561319460899) (lf 8707800060372300988486) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 7084369463003828371480) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034097864) (lf 8264961099116549947444) (lf 15034097864) (lf 15034097864)) (node (lf 1957999) (lf 90170020102166) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074183301) (lf 17248813248) (lf 118760409858116) (lf 11074183301)) (node (lf 1288081172555022350) (lf 819754099167117364) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12685058221) (lf 8265006121918684200988) (lf 12685058221) (lf 12685058221)) (node (lf 48934106505241) (lf 15033172046) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 9597722763) (lf 3457325) (lf 108862791794726) (lf 9597722763)) (node (lf 92919941079177) (lf 6641512492847125954576) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 8265105202209998159902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967038111) (lf 7969885227341442498568) (lf 14967038111) (lf 14967038111))) (node (node (lf 1225023080250851336) (lf 3293529) (lf 129757942218856) (lf 1225023080250851336)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 44535388921925) (lf 1008900880974053420) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986864231) (lf 7674674275065304383502) (lf 7986864231) (lf 7986864231))) (node (node (lf 118207768879251) (lf 774708756306296856) (lf 9003056057440805912656) (lf 118207768879251)) (node (lf 135802505322663) (lf 954846689524039704) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 954862082686828596) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380159482921549904) (lf 7305658333195195957270) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 129756331606096) (lf 10134560903)) (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 117658213859356) (lf 12819292319) (lf 12819292319)) (node (lf 123709622493385) (lf 7305586267904576503816) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 42334217805837) (lf 3277113) (lf 8560181054193896308774) (lf 42334217805837)) (node (lf 3154485291) (lf 85771570872336) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 7822230227550390878248) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005191888) (lf 9445795890026731372552) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 12013723795) (lf 3162467) (lf 8560181064089500958776) (lf 12013723795)) (node (lf 29140480991253) (lf 6715326495137909162008) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028331806791) (lf 7379517380278345973806) (lf 61028331806791) (lf 61028331806791)) (node (lf 1908841) (lf 129752305074196) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 13087473688) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 7379409283991684235292) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510599237781) (lf 109963377180726) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 7305793441184017317910) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1138823) (lf 16577781975) (lf 107763280150566) (lf 1138823)) (node (lf 119307280507029) (lf 878301993499017246) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845361676440) (lf 774704903049543708) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103366625961301253300994070) (lf 954868679756595264) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760605869319544422404) (lf 3424537) (lf 91270471270436) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 123158389325900) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 7896017198347805163550) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 91268592222216) (lf 1728715) (lf 1728715))) (node (node (lf 43432789811215) (lf 3162439) (lf 108864805060676) (lf 43432789811215)) (node (lf 103915460010125) (lf 6715398548333900709904) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013063) (lf 8265096200508301541416) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 140746884644876) (lf 1990819) (lf 1990819))) (node (node (lf 99516339658901) (lf 3342711) (lf 8560226106682844512324) (lf 99516339658901)) (node (lf 103915996881045) (lf 94568200896536) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465169) (lf 11677564974) (lf 5436465169) (lf 5436465169)) (node (lf 7315742797) (lf 8707691946493453205524) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 2483134469) (lf 16577847487) (lf 1998964) (lf 2483134469)) (node (lf 1279072875734867988) (lf 864785697394393132) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362575917) (lf 8264952078723155656732) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 123158724870216) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 110511187435657) (lf 3260709) (lf 8560118002699601379364) (lf 110511187435657)) (node (lf 1384489) (lf 14227767363) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 7896107270340352737310) (lf 117111478853765) (lf 117111478853765)) (node (lf 123160135106716) (lf 140746616209416) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 711647915559436422) (lf 3539279) (lf 127557308317776) (lf 711647915559436422)) (node (lf 11142328850567594852366) (lf 7822284257551779889168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 7822239236948668891180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 118756785979406) (lf 15638241445) (lf 15638241445))) (node (node (lf 30238650343447) (lf 878307490117713936) (lf 8781623065464292442182) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 864774696439644184) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329702032) (lf 7822284277342989189172) (lf 123159329702032) (lf 123159329702032)) (node (lf 16040911023) (lf 114359276273686) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1105927) (lf 3219847) (lf 135253084520516) (lf 1105927)) (node (lf 105014031999119) (lf 954862087988478004) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 7822320292945868685340) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 76974940848136) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13624270987) (lf 3457327) (lf 129753513033766) (lf 13624270987)) (node (lf 128104447402121) (lf 7895891089861657165840) (lf 128104447402121) (lf 128104447402121)) (node (lf 118210990497927) (lf 7084324435803647606824) (lf 118210990497927) (lf 118210990497927)) (node (lf 12986944728738600517712) (lf 7969930263337716285448) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697059465) (lf 3440987) (lf 130857722298476) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 6641530511643681980440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928820162629) (lf 1008900880974069804) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 82473304375316) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834823) (lf 864780748853870616) (lf 8707908156658962727000) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 7896161310237346398232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 8265096207105371308084) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395038865129552) (lf 107762206408726) (lf 1657395038865129552) (lf 1657395038865129552)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 127557845188696) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 105558351306816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 92369580261406) (lf 1564831) (lf 1564831)) (node (lf 1008925627905638600) (lf 101164197019656) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 95117487743115) (lf 3506491) (lf 8707800042780114944038) (lf 95117487743115)) (node (lf 15772000427) (lf 711647911062257680) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 7084369471799921393704) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214564909264) (lf 7969669056758351577100) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1220629) (lf 3342691) (lf 8707800052675719594040) (lf 1220629)) (node (lf 64325255864357) (lf 7895918115857467949080) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 8264961095818015064110) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 7969732111551181389844) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 7895918118056491204636) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 121510330671253) (lf 12214435894) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706483601589) (lf 7969885235038023893014) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204363) (lf 1112522164304265398) (lf 127554489745446) (lf 1204363)) (node (lf 101715094446217) (lf 86866653634590) (lf 101715094446217) (lf 101715094446217)) (node (lf 516139) (lf 6715398554930970476572) (lf 516139) (lf 516139)) (node (lf 119311441748167) (lf 7896161332227578953792) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 92918464454791) (lf 3473693) (lf 8707610890496253411364) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 1597516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 7379517371482252951582) (lf 680003) (lf 680003)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741))) (node (node (lf 25840603750407) (lf 3342663) (lf 129755526299716) (lf 25840603750407)) (node (lf 846771849111306380) (lf 7084360451406527102992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 783720898397323308) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 9445705820233207054348) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136316053) (lf 3375485) (lf 9445669822222513602628) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 7822203197156533583896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 11677581358) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 9002893894868871446548) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 4630814725) (lf 140753462083774) (lf 108863999754296) (lf 4630814725)) (node (lf 121506572181645) (lf 11543085091) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 819740899323330588) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 639052) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7969885242734605287460) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 14362894422) (lf 31338833174537) (lf 31338833174537)) (node (lf 954873085387358340) (lf 963857187447865374) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6510338079) (lf 8560117987306438590472) (lf 6510338079) (lf 6510338079))) (node (node (lf 783713206178758790) (lf 3539285) (lf 135253889826896) (lf 783713206178758790)) (node (lf 131403384971407) (lf 7822320286348798918672) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443753096) (lf 864785691690139692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 91268994875406) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836371463) (lf 107212048023568) (lf 9003056051943247773766) (lf 47830836371463)) (node (lf 135802102669491) (lf 8265006119719660945432) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 7822320306140008218676) (lf 16309199059) (lf 16309199059)) (node (lf 7449976913) (lf 130851950936086) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 127556637229126) (lf 4764803079)) (node (lf 122058542669966) (lf 12080930868) (lf 122058542669966) (lf 122058542669966)) (node (lf 4228309039) (lf 1008892084881031196) (lf 4228309039) (lf 4228309039)) (node (lf 12691792317210438467608) (lf 81372987424776) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 15944059559947) (lf 3391797) (lf 7674674288259443916838) (lf 15944059559947)) (node (lf 128105521160329) (lf 6346382602065745772560) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035937878814244998) (lf 94569274638376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12987084341976316444752) (lf 9445669789237164769288) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 936828446616682632) (lf 3318163) (lf 140753461313646) (lf 936828446616682632)) (node (lf 12282388627) (lf 702645109854011416) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 123156845821996) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 91269397528596) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532435) (lf 107212584894488) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 117657945423896) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 864791189114060854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7718199347) (lf 130851950936086) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 13356032135) (lf 3375377) (lf 140751984918616) (lf 13356032135)) (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705601592) (lf 94568603549726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1008925627771322520) (lf 118756383326216) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 95118293082253) (lf 3408193) (lf 8560262118987189125158) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 7379454313390888255504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 864783492532666408) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 114358605185036) (lf 1925349) (lf 1925349))) (node (node (lf 46732801155093) (lf 3309929) (lf 8707836081472738623544) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 6641584554839210524696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 7822284274044454305838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108541313192) (lf 8560036929110215540756) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 31337759301641) (lf 85767142006812) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719529) (lf 6420223628153316507676) (lf 106115288719529) (lf 106115288719529)) (node (lf 8117540287063797563540) (lf 12214452278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416484532) (lf 91270471270436) (lf 134706416484532) (lf 134706416484532)))))))
set_option maxRecDepth 524288 in
private def p38332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a299bc3ad053d4cd6233848aa6670cac3dc44cf8936133a998c49b00d613424c6c98313194cbe1ac8430a65b09b43b38718a65725bc437532982e2188c2e4532785a61d9c03882b0a5ef01b497b48b391664c964ce887092f325bc4bc53238936133c990c095263f245c4cd886ea63b006400f8136a6370bcc1a153198bb64c5e4d2893d933224f298ac4a10a52011c26153138a4e1de2988c75b0ef54c3e22d847ca61b10ec412530b8d42208a258c49909614c264cd8916a60f400481882bd20254c16131827695af01bc05f4acb95ae2b440e08acaa607110441253018eb61de297fc4990e4213f425848b590f222d297ec7b905e610c297dc7e30d314be61ba8723007609e297bc2f301aa04d2086c6d108ee20fa084c109001e043297ac5a10299488e2379222a5e7225c36c52f18d9a206c41e52ef88c206dc12852ed88c6048c12952e188b64b82975c4450f4220a2974c43b0d421aec94ec6db112f120442ac96912d624122b5c6c910a915962b286830ad5215e355879b24252156426849588d620fa0d9c6d90baa08da0d6c1ad002206ca249c26b008a1d041c982d90521031e24a842509250316063800d0189197602884be8beb002c42b885489c71e2c2a644af81a6041a044c07d011104f64cc88968113128c31a876909c5021e23a8840810b1cd425e400984da0f0c16a82b2800f017c815805b1f62001c0a0805d00b2015c7979013206a0d0400440078292001c8164009a5221db4251813d03ce138a003c4a3010e0214044805d00be015c809876d251a137427192bf206240bc304850f0e8e40a40038009095e40042e585d11ec240dc0b4804f073206bc32e81db253917a62f485f50d314b1e399877a8013002400092c6a5cf0d8421852e586b20f52971c051035d4b8621d848091db4b3447652df803e07b296ec99b12f14b6e8f68c6101d2307296cc16903e14b5e4c188ee89bb128c26e526f8a1e4afa32ec76d0946021c042808900b2015c7978341251a4afc27190352062145c3048635205e40e4937855f095e001c8198f6120021cf432e85cb0ba240dc1cc8802a5ab16f434c52d38e7613124bdc97b0ee5222e4ce888a92f74b344bd52d18e86014c260491392be244a257c5d3000a000425752cf92964b364ce88b2a5971f8440f52c987c22dfa26ec62b0a2e1372946c51913031d7c95f48bb82d610c2003c7470e42001c000928d0ee603a44c0827710c3218445d465d8012000439087470cb94b1e390865d8ee649b425944af8cba12bc4a5899d01ce222c0c252c592fa25364c1894ca587035c09b52c18946137295fc4a309bd4af63b2876d06894ace25192b2a57709f4014486b915e1b6c435896ca54b007c0fa48a5a54a229295cc867115549be3a4926ea56f4a244cf52b5856a1d9c3b58840a5671db426f52b18ed60aca957c26d05694ab60b781eaa55705a40f552a98d6647e2953c45323cd24b649692a5935a2582951c1a3032200a2950c18d033a00a294fc2f306914a7681592912025479e35a91e6a5371da494cc4a309c54a5e4a286daa52b102c930529389461db4271529184da1db415a528f889a124243cc99310f14a363a3926ea517232c944c9ad125922364c1888ca50f1f843fd5285a4ee1962941c99d12194a063b682b2928326b44a049339136258a433c867126523364d188cc928b483c4b1486590ca251293fc44d048d49f6489895f117149ee2259258895f002400084af24f3197493bc90d133a252a93ac8e113322272939c1d5045d49c6179924aa4df0024000872109621dcc936c90d133a25ea935c7850f4949a647089991349499e1798344a4cb1d743bc47818e661ff438487788eff1dfc37e8780a4c747d44d4498781ba1e4c92c486393421e7443189870fad26264338988a47b110c91e52618896122a92fc40b0915497620391fea4b709bc1388430a4b30bcc1925257821e0d3292ac229071208ba929c06d0182003c09b522b88b248aa928c86711060532927c8ff1137268c44d4885a46611f2434c869110949362089026a49709ec924c44f063d491e099825ea48b05c412e48df9346237a921c4a5094e1a6230cc5bb0c31484690887d6a4831e74822523f8f3a0c2a91ec6af0f3a20a291dc35924730bcc2278430a46f1abc11b523582ee0832919d20f11fd21b6222879d0fa626144c3886d10c624b44d088290d02480a918c451032e0912917c247048611440d7522d852e404a915c351076948a6201822ea44f1abc4135225833e08c2911c1d304b948863998778a43f1cfc261521d916225be4cd88bc827704ec00b813c920f21ac48348db90d6236a429c85312de1bea46bc98b11ad486e19b898511a726b4469521982d200a290bc5bd0c01485614082e6a4271f4c4149211930e483e4d189a0a41b1174905c4812413094c903c8fd240b26b445248ad92d622b2901c6830afd480620291ff8892122a8fec2f323f7113c19051f988a6091a8fbc6bd0d7e332a8fac869114147ce072823923e305348f7c89b134622028f6d1ed1aa2039c58a51ed81ca03bc5a351eb8b2647a635e86daa3cf066412244858e1e1c1c12e81d503a6207a241c4850832120a8f2c6a3087208da8f1c6bf23c3117412851df817608c236fc7b30fa91b7636f86810db947761f484590905476e2c9859f1c7d) (ReplayFast.packedGroup 6 0x268c49248f5935a23d2472c9ad11c90d5e4c1835692af260c4ca454993261522428c99b10a11bee4bb86fa92ab25d437d495392e61bea345c95d0d1524864ab868a91ef256434548f592a61a2a479c95b0d1523764aa868a8a9324842a4442391ee108a464c8f50845216e479842286af23741ab42f191920bc2005c85b0015216642c800a90a32144005485d90ba002a42fc85f0015509638787a4a8471d9426d54218d664d029cac66327294ede03593b687b7128c1ed53cf89ee4f3a1d2c4a307490ad613682b4a6db09ac9b6532784da4c9a13bc72904ed4ca6253932889c7129427152ed8d8a4bb297cc2c725f11976250865ca83f119c93044dd80fa1372969c4a125a50216250808485ff09bc17f42b184da0ac2157c26d055d1536252854c852709ac149429184d60a42146c26b05190a3e135828e855b09b415644bf894212fa262c4a10989138625184e086cb09c41b245c9894e1722145c26b0515489e22392268983128426044bd894212f2449c07b11254fd63b493f4801301ec00452f188e24bc2948c07f25214b4625092d0a83b10bc21683d4a83716f431b5419839600a2477c12700510ca635a81ae853f1d3413288ef053d0c8e19184290651505e0399298a82b0c7421853a7807a4e9aa09c07328231d9495f53718a3e128c31483daa5bb1e143d148bd8e9622f496e9370a81f1cec99b523b88da48ea450c8a1084625ac47b540d82d250329eac07105a64f1a463c8fb118d245e16093d4917b099424d88bd122e0a7c26883a70c1207c2a06c3d103e14ac61dd843091df25e43b9489384da0f4495843f7930623bc1fb41c79126071aa05c26d078a1dac15753c784da4f1a9c6c769271924ee4d1893aa74f126439093a6a813493c23d529380fe4a4a2fbc16d0d3117ae2fb85eaa80f0994197829c89671264259540584ca0a7a9eac2650e9a4f529a5c07b04da0f449a554038e724a1a04bc02f040e025aa00c0d30d314ffe03c9298a78f1dac9e353fd8f0e1a62936d26d26e14fee9928096a7f3059c0fe81c6a7a318cc9e853f78bce1a629fac4a300fa18d427044df894601cc26f53f38ca22f6a43dc99b10f5267610e899ca7e31b2437a48f1935a23c421148919122260c43953c98ebe4f229f7c16703fa174c01e8186a7db113c1d153eb8e6249aa9f4c70f0f714f9e1d593b6a7cb088402180bea7c711ac900528189461d7c29084de8c0f09b494046038c061a3c3034893912623ec4a844c38942130a9f0c6b504854f7e3bd93dd8dfe1ee29edc73327b31d743bd53d788520d0a3bec52b0ef9223e4cd888ea7ab0eac14f533789420134260499d8c5a0f1c0f74389871e0e24218490d84ca4cda330c90d0ba626744a58660a7a7170434c46278c4e24729e4c73527914f463178698a79f017c3aa43cb87960f3c2184971933a25c437d42b384da0aca4c7c99b131d1df639a877ca79b007c08553cb84ca017499bc757266d026e23a843081330264000809aa793144c3bc53c7878a0aca9e2c7850f714b6610a92d8a7871d6c3dc53c181ba05929d6d3ad0f454efe44d88a6a64b4c9448653bd847a06c22fcc5f90ff54eee132875707620a7a9dcc73310014ede1328759053d00263b080088eab126c3aa860b09a14ed623b93b38da209729d8c6130fb6203a48cd28312314ebe40f87630ad5189e4af88c48c47189c3118698a75b1c3c3fd463f89321cac2e884b28c7b18f4349863ea56701fc95953ab8cce4ea62de863aa74f174c25953a58e7e17c498a521f8942487a9d1c7550c26134243ad37100be25fc04b895f10e90f6e3b4807309c10f661ec842b07b54e86020815326a14e7e399877ca5f3098c97c539784ca4e5a9cec46b24b92306460887d932621f29cdc011001a07aa9ccc00d03d94e5e3a68067053d136e25184da874b01e426f43a1874a109c1d053958d624e4e36386f0a50301fc940539183aa1b3c31d538f83321ad4300538d8c52136a9c5c5230e6a1de29c4c68d270f11c441e41f383e63d8c103904083e708141058f6a83df07cc00c81eea0070fb49bf4e719ce2400c80682c52085400e16482cb200539c67408e77058e39c29c2ce5f1d0e0df4738538384d6012c145538188ba1afc9794baf87e20f8c1f68baea6ff2eb41f98dbc9eaf3d5c7b5904103f63ee27abd37f1ec6080c7ab537f841207f47d9537d82d206a2401c7f318d91ffe358866f0de11eb640187010ffd1ea63d686ff0f514dee379852f0de94de635580e925d61e841859377934e233e4c588cea6eb1acc9b9c6c90de1234648488d0a6e31d2c3b9536f85de0cda9b6c743052517ae2f58698a6d7165c43649a1866e26844d188d4a6d31f843fe53678fc21cfc3fe5365884a4d8e365825e856b11bc23982b4a6c311b41e9535f82d207b28bad17522f21eec8bb535d924a268c497535b8b2e16ac2d18e3ca6b31cec935427784c600dc1828276a6af11a4900825d26ab05a40d75353819e04d29a8c0cf020d4d3e92d84310fce0d929a6d13922761eec89b5245a48a1a629a2c19126894d2e3b582b4a693119c94f534789421ac426246f9885210b424846f78df21a3437b48f98846242447c48e9933223a29a2c6b504894d0e190832905ea04129a0c6cb0de14cfe0678104a67b033c09b533b84de0bd4014532380be4c8a99cd2010816)) (q (ReplayFast.packedGroup 6 0x563e23e958da46620a2ac5c8fb0ac156262a18560ab071accac155878f361582ac2c1b50451560e9548245009203e40c48028ab03088c3795539888254e4413557f91d222a2abec73f098155ee3b382aeaaf31acc1224f4b82763d2aab7c4532add55de2e08174aaeb0aec86a5573855655c60968342aadf1acca7c556d81fe0904192831f032a559aab5c6c502460952ab4c31f2acf1cf414855658816028c117556384f60e72ab0c44b2a4d557e2de8638aabb1fb41cf555b81fe0902a9ec6af2a795566363866b0de5555e2a1857eaaab067c1cf555388620d94aa8c70129d9553e2d986f6aa9b168c42b554b80da04faaa4c9a9126a1b52aa3c3950f5955163659222aa874ddc183551988e65462aa0c76909b554fe225952eaa7b0d44471c4410fe6060c1c188e311c247d44d2823b105603743c98324aa7705ec11b5539a4d20e0aa9bc3a32a6b10bc1905533885a0c82a98c0dd047554be235884d092154b63438566aa5705dc2ff53e9a75e1d8c9f45529834a0912a21c4492885549e2338490aa4b119c1a445e58bca1a62a91c6b327cd54861a888f0aa171b1ca85551faa0a158aa8ec43d0d4a03bca8dc183047554660979362aa2f19c4a8ac6b10de5544e20580c6aa232134a87c46b251d54362b395050475542e33186f2aa1304bc1a455078ec20aba46dc8db126d5416493889eaa071da426f48fb91f626a2a80c741051953fe2a68698a9fb269ca7dc9270acd53e607f8246912b226c44a54f78e7653d618f94f385ee1e8aa78c051245553be39c87fd29db1c3c3d151ff88ca0fe48ff54eb809e0a2aa74c2a30685539e1ff877ea9cb1cdc14654e38d6649faa70c6b3048d4bd603e92c09d3703a408a825325ea39be44188aa9cd75384737806b00d239aa737d4e11d36019c73754e180b6017402f8fcea9bf084c9af54dd8e6e536e022828ea9b3525c1bb88eca9af01240d8823f0d3153563dc86ff0ef1486603a9218a9a71d6414e54d182d60d92a2dc07728b5533e19b88d711915336364883ca99701e4a0853fba7f618faa64c04b02c932de2ec8cb6a98f219c47b545980ee5162a62c74d0ee5530e02493bd0362496c8f954c1889a122aa5fc8f111960c2aa5ec70927d100be017850328e9529e025828e8e871d0ca53549d809e5272a5dc6cf04bd52e60068290a77b01249de54b780f60f0c15954b5809e1d041cc8290a967250c30a54b1809a12faa57c74300a61312a56c46524b952ae3c682fea95305a41c881aea94f014c261461f8c4a187c34c5465a8ca09e2a52c5f30cb9528e39a8523266d52862b3949f924e23daa4ec2db0e6e526e1c88290a92f0ddca4b549980fa2602a47c75f291d525e3968278a92b0d641eb54938ebe0e92476c8ed07e95196a328186a92314b43bf548f8a320e9298fc76d0561024e98f809290ef01c4061485190a221dc0784ad784362b5aa46c3ab19f9522e01e837504f1522603383ab2809248649e8920a90f1d0414854858d1a18eaa41c6fd257d520637e828ea8ff113c92c547d839e05d2a3dc06f0432030aa3cc4672401245634986f090c324544308278a8ef0b7c06154758ba612ca48fc91f09a151ce397930524fa12caa38c2b305620a4491d828ea8df1d0c148546d885a0c92a35c0470a4a0302a34c743051d519e022828aa50301cc9405465911a22daa31c74d05860a72a30c05d0586025aa2fc84f090e2102a2ecb4f16a219145a6526d8e4249b401c545b86821d9c95748ef82d223bc9af54598682266a9fbc5c70fce05d22f7c5ef27ed515e200848aa8ab0c543c49444a8a7119424654518db223744b1544f86b20e6a4bec95712f9513617d8718a897183c40745fb8bf61312a24c7070f45511e3c6944581a20bfaa21c46b092151062348490a87f1a4c2ff543d8eb650ee398877aa87311c42185437998e06dc6fd53a78eaa182c9d354358852091aa19c3bd03e1245e03389168cc3198448454318eca4a62a17c6b10bfd50b623b923f8da2097a6f5c19302e900e601c923e996f1cac2594c9f993e32dc0db8dea993f06ec0dc8c9ea85706ec2685429884a0f7243ec87d0249509e023940d8e6a13029f3c44d04894e9e48d894d0cbd3ebe7d79006a1470d6c0ba49a39346428a43ec87d10b14e8e01c874b247e246426853798d2a1bc2989c6cb04b53ebe805860d1f5d2c1e03992c096072c0c2c68b06a17b42f486084fd21754bfe06984e2a5d3481412844cf8e96133a95ac627276d491e3988778a47f156497f50bd89e2139c85e522b8e7613028f9c0f50051400e2379362935b1acc12148c1824a230414e491f923e231c14e49a3a1560b0484b499b8ece0ac24ccc88d001526563b684e083671a8c0d9487589f221d24c9c84925d1262e22191f2930711149bc497784da4ad24bac445247d25ce03d940c92d7126c9d1496980d64f9a4afc4792005257639a931284f3098c13c44ad893212b225ac4990969256e1f0922a85430994150429984ca0a62268c49b09a10a76132829c8537099414d495988e6491a269c49b09a5242628093a6915f242445748a39212228a443c909110d23ce4b588f2926b25ac4b4492992d624d247dc96b1251217e47d885e90bb257c42e494f92be253a48ec95f1239249e4c589269107262c44148e19332238246ec9a311b9216e4d1885a924b) (q (ReplayFast.packedGroup 6 0x65c2288248ad8f1144122569b85e60c8274dc4631d355686b5695a08ae7018c2b9434b8d060d2ab24c43b2c914c8627b9320a4db13c493653a389e24e8a330c5010cc159a635d969aaca71c7cb3455e388e2578ab0ec5bd2c3958ee2c3963aaac71b0cb29553b887e54eaa3ac44f2ac551862869460a8e700fca39403d807a51d2a19c16f28650d5e134835685e3099c1784549893a1522b28c4432ca15a562239694ad0701ccb4154d380d6534aad2c6a72b49537e03794deab6f1114adb54f988a653e2a94c6b52a514e36251938cad8b11a49b156c3910a4c0ab60c44d23cd0ee639e83b88bf71cfc2fd546980a651a2a6ec2dd29b9509e2959426932b01fc4ca536d80a64db2b5fc4692c555af634f859f0db559463569650a8131ab4a049650ad771ab423f924f2ca15ae6968940f063d5ade1228247019e4a8ab5ac2a900da0b92b59c1a30491557622386af1136483c11b955d244d5ac6353817d088e08da9b0c2a326c14e1e3649386ad5f10dc23d562f8d5a58baac1c4532b055ab607f95dcad5706dc8f156a9909e0432b53c6bb0d461b62b52c42d2d47109419056a184a639bc0a7569f88a2479a4ccc0cb006a2662b4ec6c303720942b4dc6450c3153a623694e8ad331b4423b883c83a7074c23783d2ad2f10bc213827b064154d6227953507395a563578238ac5f039c11c442388ee09621d4c45905de11ec21183a906610ee6025831b05250ede1dc841d076d0ad615a825ca79b1b042dd962f0c2d21d6018872310e94ef6024823d279a4ef2a31c05d28c55a0e28d96828bf701442fd5693807e1cbc259569180de05a410981f09e7f3cf479f82bb1cb95a3e0dc81bb194d4eb639c93ac853f0eac14f527d80ea04fa65bc72f196d2186397803f10c132de01f927c90c332dc1be8860a6671d64035896f26660a72b46c03f0e5e4c12923c75f248d49f6258927d26094c8e2b79322a9170b54a1d4acf8e5e522a564cac9159e05f45704ac9830605fc564568b8602042a94bc845252e20a2b42c04b2d095a260ed822aad0f084c05e56858e7a0c6c14753258ec61ee204bd325012d5196396837d28c9487690e9304ad07056402080c0ad031d7c3bd48c180f60f0c1564573865e1d4c2b988c0acff003409f567d80ee04fab3dc6af088e20a2b3cd20708fd4c7e03f931eacef233c4815675a3da2bba4ccc999030d59ce39d80470a4a13029e1c5310efd2c063c293c295f72b7458080ef15f559c620482e0acdf1d843bd566d8eba210245ac761116959ae3af8778a6471d4499148b585aa1dea078c8b501e1153e027854ea643017c99093ce85a30b443bd532d8f0a4cb24b5c4a1094614ea049c09312d559a63a48772accf0a1418f56658ba22a4ab31c517282159863ad938aacbf12c49928094acbb1afcb0f565b8ec20ac2b2cc4392caf117423f56558a2a144c17256538372093ab28c0ef0471593e151840305d159360cf84090459592e39d87390bf9592642486a12b1d240622c83b308fe23a64748900ac8f09bc1368342ac8b1ad406b8698ac871a8ca9d564183be0794014563f8b7a19942ff454f8732153ab1ec2f9069158ee34f95b0ac7311bc36781e704b9200638486fd100158de29f85370ebe4a62b1ac6a32c3558ce23781d304b158c636781d504b558be2bd962d90ce251ab15c6cf03aa0972b14c46f03c60962b13c6a32c3624cc36c56258b2a1af4b11c6a32c3624cc36d4887910e25b2b10c6970d2a18eab0fc253061f229436c4309861e106c184561d8cce581ab0dc44301ca08e2b0cd1971db213b48d6561789ce13fc75d48f3908e23cab0ac7870a99584e35594fd2b6d55c60cb83a08d1310a421282a52ae1153e3a08292870b10841c2434b8d12153c2ee4347869610b41a3561183324f82aeec4512bb94bae34f954925d5583e2dd88f4ac1b0a8c1ec48f391e620a2af1c81b2bc5582e3d69160ac13043c12a5607833217fab02c2a3283a0d122e6c5cd11e9580e0ec822eac031cdc14955ff88ea20faafec6b3246157ee49388aaabf31b1c33586f0abef11ac42695e8abeb1dac15755f3a8b6058aaf8c2ef130557be235848aabdb17140ba55eb88ce497aac0c44d28ad123e359844d048a11ac42686c92b02123aaf4c449080e123aaf3c07705595796177879f01de0c2a19bc2ef02460cda2efc5df1349578e0ed83d6abc31b2437955df8d9a1252aeec1970481236e19b88db0afd55760bb955cabb7119c92e551d888654743f988a3135656daaecc6ab105152fe17794beabaf0a941558412abab05b4ae9c7e50b9157463f394d0ab9f112424753f1909a4fc2ae6c8f111960c1aae5d5c5066d572603d82acab8f1cf414655c5915a2362ae1c36f047557069348380aa171ac4a8555bf8852109421382a3068a20b41ea47d1857a1f42adec8d3066d56ee06e95b985de0c2aadbc7a10d5620aaadac6ab25d556ce3f99538ab63150c2b355af8d9221022efc93d0bbd56b61559360ab571e1439c87a2ab5316bc0b255a78f3620a2a2bc46528ad569622087f3104d568e1ff848aab43114c07f82410312065404e80b5267655b2acbc0fd2b2d567e1798475069156762a188f50b9e1582acdc3ed08f9566613d839aab2f03dc01454fb81ba53eaacac27b05c1176e2a785daab271cec26148f391e626a2ac8c2a907a5) (ReplayFast.packedGroup 6 0x529aabfd57f0765591e09b9646b0cf0e6cc21828e861b4ddc1865865867a0f52c31c7310ef6618638387a4b0bf078c0ee8028b0bb614cc2dc07b0685074e1ac81d2b0b31184b8158578b7a07c2c2ac04900960e82c29c349068661463b382b2b09f211c714584d801a04e2a55c0d52955612e2e28698af7711440d097bab09310dc24058479152611609e820ca94f610ca53839ab0870e6c3a0839eb0831ea4819583f888a0c2cc1ed377105556462379590adbb0d64b6e55cb85de572ac1dc6ab0f3620aac1cc2e305d601c49575837808606aabbad775061560d614a83d4af73066cbdc583380ea07aac18c45f11e160be9198480b05b48cc91357db86b25f6ac15c46904bd60a636781e704c1609e40d9494ab971eccae54e9f88d2497274cc2c721a93a3674c8e8d058e3a7a80ac68d0bfd39ce7398e77202a0b0c821566d8eb659b2c12c58b02320532c0fd24f08fd47be83590730ba2413244ad1ef02a1084644a8210aaeb1aa4c0f4e8f9d1e425e85595751d593a3e74782c30592425ac11c4612d415f4ebe997ed1a0160863548439303f05f411b581d80da01c41a1581b83ae56b2be5d7cb1c51606608a9786b02f3adc86e82bb21653a3e74782bd1d2d5fb6bf68e06b02b039c11a5813888e58bac08c447246d5d4e08b9752b01f05042da935b20593cae08b81c11e5560362758ecca8ff111ca3f580b86b20f4ab87c06f2e1d5d0e2239742b013168c2b34f8d9f1a07e47f1580784ba01d412f5805889e06840808240b00302f4c0080430481600e8098f2f065e40d2c00c04101795ffe03781eaaffb4c44b36877aaff710bc18f57f9808202fabfbc77b26221d7441d501f8b921a62739ce7305820afc7404e73a03e0b2c73957f5a0f241ec3dd9076afe71d7440f87010ef55fc61c58430afdf1ce41d057ed87d62f82bf5c44f050a06841cd57e980de07c2a9ac2872a695f9eabd95f510755f9600881f0afc70d241a187672fc301c415944d38f66134a3b9c4e50ee556460f19590afbf11cc91c57dd82020c7a30cc6490c315f6e0f383d6afb338dc32a8e52ade71ad4b7957d7abea4a44156807b0c795f5622c83e908fd5d0e91b922702ee5d0a210c33108420ecabe9d7d307e60fa467d57d397660f9c5c257558da211dcbaa57d1885e0e8abe7c43b104d5f3640d8840af972f841f98d1aaf9309ec19157c787fa5a22be2c7b7010d5f0e2cb97c29c87168c72157c3ae06045c92857c1aeba58babdfd3bf2c5d5ef6361920caf770a041cd57b985020e82bdbc4750f6e0d14bdac76b2ded5ece07391f0af63045490657af822e3bca0e9c2a303a55eb621c962eaf571ebc40296f6af531a3c31c57a7843a0972bd2d2052f471174b8157a1a56618f2bcfc1d909ae18f2bcec19f06b65e32bcdc8ff09015e661389744af2f498cb4a547fa41e226c3579695105203743c9947eaf2b0bdc218486990d2053aa0cc1d128315e4e03680c0af231e741778306af1f5d7491b523f88ee043c91f5251a4a222aabc6c1cb2aed5e2e13d87930fda54d2bc4c231045601bc060578782763cba9c7c6670b7a4e3abc2c6af10515e0e2318252af030d6c91c57778d5e111cbbb8236aeff19b4117577d8c8608baba7c1332e9d5dee4279698add356d447d96e8aef3045423196e4aeef498c9135775919e227a9a9d353001a4d42bb9c25f019e5c72bb8c07b05615dbe3689222aedb1adc34c576b9caa1924729576984be0354b8e57678ff60e7abb2c18f034200a2bb1ce0707d22f82bb0c0e7124e5b9abafc42f06895d769278480aeb7481c2405759874251a430156e98d561e84b744c8b88b6117464557578f0a0c82baac97700ee48fa9eec6fd27b95136217842928995d4e2cb814e97bb2f740e08b78aea310bc214839cae9f04c4014574d831600a2ba5c25d248a07c2652cbb31c0606e46525749909e40ea1aec35d0fd5353e3ce8d4ea11f423c3dd9086ae8f1aac3578c5eae8b0d6c01455cba5da118cae557438fda0e8ab75c8192dd55d06a0b800d008e4a6429e486990d22412b9fc3452e6e0d22b9ed06d20120af480d573b809a14fab9ac2452e6a091aa26d25b289a10c2b9cc45d08b23292b97c45b2e5d4f1e03b93c6ae6f01dc15957358092041ab99c247048a01249a85731a49e120ab97c4591aed5cb60a48ef8ae5710c41c3831eae530d7421857278942128c29a572583820932b91c7010dfa207ab66d6cd07455c86218925b05ee1c62b7dc44f2df55c7e03d8976ae3b097412f807502715c6e05e8538ae33481c23d5717809a1312b8ac01f03e15c4e9929698ae2316d483a570f80da108ab80d7011c515c3614b970b9cea5c1c80957098b6a40b2a0bc53f282e14d2b83c07105595c064279700ae0b035417f5703822e1b141295701908e40eab7fd699264a0432b7ec28506455bee19096f9870e10c2b7bc6d108ee2102b7ac79d20655bce0d28248ade30e4419156ef8f6e1c62b76c387064d5bae40a8718ad6f1ad4b5b56e981d25b9e2c595b0ac0f19ccb0356e58d86094ab71c45d04a55b8608b920c930710ecada89831356107cb6fc90709015b762378430adb706d4115552988a254a2b6cc1c10d860942aecc79b2bb15b5e14182eaadab0be4a7456d38d5e586ab68d23d0d5e498cb0d56cf87e6120ab66c42f064d5b2e1c58326ad93)))) (q (q (ReplayFast.packedGroup 6 0x113cb9047f78fee1802cbcce151a8a5944628574d80925d32c79c26d05c1624e44d9650ae2f46ac8e184f91dad54de2279536adf31cec25e54398e765c5a779c42b084a0e8a72bc35b07450526238881531e5051e0cd8054828b05240a28eff028639f20a2c145028e395a72dc073008a0302452c8a504a1052679a8ef30292396a904cf2f312640b2187c6bf061e0942870c0e901ca2fc285bc45d241142660229792871b0e34b7c4e9386b250e2748d723250d3a361148391045d0a7e033829e85973a4c1658e91057a0b2474642cb9d260b2c1608e8c9d233a4416190989d273a4c85b82b9058a3a3285bd0e105763afa749d0b7213a0afc7495977889e013402896cc97b765545ef864517b565d6217842907455cb6816972d1ce9610ec218e26b2e71c242e457d18e6e1ccc9a1832306420124be859718ca6195c719596fabe2330acb6c4512e8b496cba28430b2d701cc0b15969a466120acb3c6d328b965961979146b2c71c2437e87fab05f10ecc1797ceb2c32dec3298cccb2bf483cada595d860a42a2cadc6bf08ba656636d88a504a5655e231965cb0871914711561f8d7e1174b0f5767873e1f84c2197669f133f7475581f91f11655632686531ca121a64348482b2a719347135715802e5c52b09c7a1088a584aca8c7150e16207aca7c6b529f1653600c800d03610936231824cb29759449279848b29302d40b1594788c65a72667cccf04c16516192804f2acd643e03d8638b1f71e74ae657858f3e03bc184432d888e226c90796952f0a0374c7d424da40a2394478824d065a0ecac4fc6af313e48f2c66d38329d609021ddc43107760d0aa31c44d319932960cc824897bb2f7465254618876643a995d46326565182ca1c7410ff94b2e3f087fd0dfa4b2ab0ec6b52c39650635a8246b27f0ffc2028364999f0f342184135826a60ca5eecccf17b964f639882e2afbb09f4bee593b82020654120592b878e10421e6c3cd325562ce22c98b2b2733be473a81431e5d6136007984cb26f086412e5935801e003409b5933808a02f209ac01f003204d2c98d74f264964be17182e101761de27c5c37706ea3e2ac96c6cd2bfd64ae0b79926b253102414080af05c1649e3f38364aa3710fc354951ab18f0734c63592588760f84ad29233261d648e20080c6ab9f1014ae758cb836e632ac90c3ed1c51647e16190dcad671ad422981012d65647607388952c5d646e03d92acb1d705ecc7548f982fa3dca181c43d06060ddc1b488f8b23309d480058a186a26282c8bc43b105164563969304b2273aac75684f51d4d6446177843d10b54f9629793e49057110441558398dfa1cf4c1c438387ca0e0ac1ac00f003e06ba412d20f104a0dc6466885b06e20c1a198c8a71156216c46b834f306a0cc2a20c44d2881353e3cd8d4eb21f211c906590d87de5cc4a9d48e9b15a23a41db57bfaf7e5c0ab23c0210036591ac85c67323bd62ce1f098b2b2131f048185907863e1e1439e87a2b14310fcc505905a06640d43dd9030b1436284c5859038042006c09a5901803e006409c480d92ae2032c7fc46b31b1637623598dcb1fb23ecb7358fb8f260c8aa90c45f2a4149d693a953ab14f10fc0bd98a72a7563e640d93aab157111cc5558f7930e23fac7ac7e90b8a0d92c6bce2931ae381ac79c36107a90e061a88380b1e30a8cc77c46d24cd171e2e387ea92030d441f08900b1db0d8c21857c1803e004408255398fe61a9c0bf9538ab470f941bf41c988ca568a0e2c4392f8100160e48005038963ae0bf8c6ab1d31104aec58e7b162498cad258e587de607ca9d58e384d609b417158e18a86162c2bf58a183066282c6fc0410209497e234925eb1bb112cad158db88d263662258490b1af0f846ee58d583720832c69c1172ac563460bd8f60b19f1ab4b7357cd88e25f32c66c3ff0919619602582e0b05311bcc14575f854653a41a3842f30c9583612781b52c1a4d84416975eb1971184472920507660934c64c295021e0d0ac22d84511390de62238378b18f0d7c9b058c5886252ae19f94aab1870ffc06358c1821a5a64c5fc485264962f61a182950765217e0bc818110bd23e647c89ab10495d86bb089a6b1770bcc92c83213173012c19cc73705210cd619c841f066962de399877b0e121ff291bc73706450de644d920f246e0de491358b3b166256ac5ac7612e6d62ce474847ab16310fc3548183046d62be35781832b6562b622c847e930f111c357889b241e261ac55d81324c65762b6cc4612db1261eb4a8987105162a644d8236a8df014ca3758a7913a23841bf58a58e661ff2c51c4670919628693a8382b13f26a48fa953ab13b004400c80bcb1370c9419098998096521ac4bc51b0c71625602580490735624e0a38e74b1231cec29d588f886e0c1ab77c7b52ddd5f96c4097e5020d623621b830a83a710240e9588b9d521f347565889801a06aac43c04305c162162df8698b1070d241a280772679620600b800d020d61fe2398490b0fb0f1cb7b587bb0ce01141cd57d9afb22f82b57d24f2d5d5d8ebb18e28b0f31c243bd587788924cd2c3ac7a92119135626a853cb0e71cdc39983a0b0471b1408b85973045333e0dd81b7199d61c63878707103d61964169864b0df0cfc218586d84de09b41a2586ba6ee2092c34c6cd1081529e22896f3034a) (q (ReplayFast.packedGroup 6 0x68ec4e28f1d1e3e61844e04f1fa0d61bac83f4f1d9e3a68dc4e0c9c115253c7600a823300460414d1d89c530c23c7454f80e713953c7625284a70d323c743728f1e938362ac4e05a37951669443379a36b4ab11cc12e5a53889255761ac83f92ab969465639a4d953e68ecd268963349f226c90796950abe59ead26c9c50d5e6932a8fc0e72a3d68ee4e2973b158e68ec54f5a4db4821b6ad1dc4470d5e6824aec879b0d0e562ab9dda3b2e76692e37286eb248569260bb9810b477128482649c5951668ec4e25a458dd21b8c92149c5938a68f4d228ac70cde2ae2d22c9c5347a691432184470d5e2b1c55f86750b7627bcaba817d348f227449e85dcb48b19a45635a4388921242d1dda3b153d2716d1e85830942128c29a85370e161c0c3bd80bb05be02e416e89c504661c443818027002a1c540119a3703561fec1d087a3020a690c54998e714a5690ed1d9a42938b603c4e25a438942690c2adc55b20a5690e2508efab4831af45565a3f81721dead1eca9f0b0e2ab2d1dc5590aae5e5ad1cd2632cf568de25084a70d6267ec2ff9a358fda68ce0bb9776b3f7128425399fab4631b249215a2f8dc21b9c9215797af2e59eac30c5d10ba65ddab9dc4a120b14ac6020973aa297452c3098fdc87830f049584cef8f0a1e241a44c018dfa61825bfc17f02f6301a0a1ccef180205f45bf409182860242a15c96f261250aca0250158b7a4054aaf409384325fa202dc05b012566e62269526a22f445ccdc5a2d888a1e743508828b4571134b5b5a298e724da2d13c047243d6886d10907720d613c482e5a2599a2191c66650678ee231da7e1cfc31f6a183c8334fc38c1a182c7e15055a0aa3d942e88f70a0ab17542e99054b44717fcabe86009c57167c2c98e2ab443688483684f520b5688628384ef20bd687e35886f0b43b40c41639026b437346c3b88e36b433258c8f55687888e2214b3d4d0780de5a1a267c79b0f3a3542032c0650ae2133a676cd070fe633b2a4dc04f29354f2e15f93ca93771e6c4dd426584ca1f6c1d886fb118e0a82a54c04f29514cc61dc8164a56b4ad4998421782d2085c0f85a178cd62c1ad0ac62b25e912b639285d10aae12b2d09c8a330256846373861eb41f1cfc90b5a0d87860ad2d05c1ab2bd206c2d04c59f0f364a5ad03c44d048168163ad876705c9680e1c594d0b08b05f4c229574b40316ac08a91bab133117435f929cab97048cae55847888a1e7494b51bb8d7e1a844229958a363045c2ca995a836723fc482889b241e24d40d99226a34b1b2c234825ca33f06dc97783e5308d3b961c998989dbf113c91c97950f7118ce31995409dab3b5476f91bb09e6472a76fc4f70a1246c276acee51dbe13bc76a5193a33e46c48c984fb2375467e8cf91a509ce472a8cfc4c709de467acffc06d017d4cc63ac9330a33f467c27491b0a33b0ddc8ce59fdaa321ee2baed75d23c967ee35885fcb3f30ae474e59f79d4a13a475359f5889a6502cf9c6970d2217f2cf8c0710561622600c9888b3df24cc36b56c3886a1e74b6156ed836e118418752178d62198c90b56cd889e09ecb66564b889e10bcb7653fdac964ff43d159edb0224efc12859ebaa764efcb4e555586b20ff4aaa59e98896515acf3c4730da250b412e81cb2e9d596e21d879d2b1a6122a5cc6a315dd20ee23a883aa2df1d7c26d45dfab4a1fcc2ef407780ee596a88bd16f0a0a13e488b42af855e0ab437e94b8851b0a2c146800d0dfa0acac0ac6ad3029581e35a960690eb0b2443a572588c25c92c63c403318d5ee620497b8af1b0634bc657478d425d1ab21c7331169171e21f964286c70d8c2e359e5806240221d4c8d9075122f603588bc91c71a9c47148f3887623caab6c4532ad923be03a88eea52f1a8494b59e3896e37ac01459d988726762a9ac7332a69677ecef810a9d8f3b1c27e8ee0b2cb2e5c3268d5ca7e7195c9f94f459e8a659486959e1888a209acefc01f035567762218238828f0a140a359db802e003408559d9b03e08e2a3ec18b28f9675e75482bb21a1675688c8ea909da44a2ce9c73f0989674608a9956b39f498cada59cd88ba5a72ce5c89b2d2a03742278325085e5572ce4d5b516215e0e08a97828bf717ecba859c786b207d2ce2c8a50db5670e4498636b3830bf43c84ebb9d7213ac75d516fa23a13b48965169a2d213b48b759bfb2ee12facdec8ff08f9665ecca9996b37710e494e59979d8e665c77059b99d5a3a942758ea6b36f1a5c3488600b36b110c11b59b3885610941ce59b18dba66be42a8482b35b007c0088106b357157c77f59a98ce614f2cd3c0d50861669621783592e7d0d6e008835b0326619ab79c4512de5668e14280549bd717046f559a18b8207d2ccfce7520620b0c80951958a0a4652b5dc4432d7566760268602b3375d941225999887208e2ccad995234213b48d9599789d63b3accac4f90a0a462acc9d85526a151f62e2947cb3231ccc39b839cb31f1cd4261598db31a2eec3268e1eb31b194c3228bbcb2ef014ccbb598b999a1914668540988865022854d0a921a60aec75559898876595acc3c1b5061d642e204819f321563ce13598f2b30b039c5f259838d7e21ac127598186b265fe23883d29bd70d6c6f5597d8e7a536aa3ec35b28f917b622e84808bcb17b42f2597badee11dc9fa825cae43) (ReplayFast.packedGroup 6 0x20d44db9513017a2b1cd20d03b1503212c54049b7817a2b1c2518027003a129c4db89eea03702f42da8ac70946009c00e84a73482055c4f7942d0d9a18dc4dbc639103607aa48fca53151641ac251905b017a2b1c529870b0e06128429b8535136e1dec4f782b705ae182480d875900d6247a4dbc70b0e06128c25089b70a6969062da9a3f816e16ba4efc45d087212024edc7b913a304bca1649b19362276c4ef96e913a168e6ce692072cad68c60dc8fc494d31c4401186b70862599417f4a17b4a2128c250904d20b613ac83649af935e29a40dc8a16b4171a8c21c9898b3f71a8421d9898b3df67bcc5859c586b2619a51dc4a114764162ccac4f91d890846aba817d042163862648578b1272124be7485590aa11fa531d89312c529162c386da946328c4531827514896316351898aae4f1af435f8a20a9fb11c4368825d2d320f1c0634aad88c667aa4e5caad0b2a272a4f7c9ef0c9a2afa8b4c5890a8653f275fc5b523a13aee75d91691d7d5996013801508a65992b47c3653189599607f994f035e0902ad8c5892b61514e82a8f6aa79f0fe4a294a71889229c2927c81f1e5711dcb154f29843a19022b2d5d90f36269c49385649d773aec27c850522c93c0638587030946128405b8a830a76102c3bd488588822214ad24aa7a4665692541c0b7046129d6927823694e30d641fc839e94df0d641fc846507a528f62c392ea9477128c8349a3909d6421a516c9330db9289e2cf8a82940b0b4c15949f7b1c24a2444c49e992c6483cad249c18abe176411d482385ba0a4205ec9c5017a1bdc4219a4c817b02f43858703104616b43bc48238e221c0c3d18823206526ee2359a0a904702f42d98531002a2714011810514a600744dd9a4b327204e43cd88232ac2270a411c9fd104627024f2d309279d26de05d877a9047211c53a40bdacca128c2508535017a68c4375903a817b02f441189e5108e26da4f2c0bd1046271438887030f4600540118105108e29d44fb879b01ce3c4a411c0bd0946128441185ad0a69208e5298a71108e5c9a05ec0bd1046031a4e1c79b0f3a28ea411da4b14a6279205eca530946128405e8535151502f62c187030946009c00e80150942129c01196650a7616b451680bd080a0ffc4e1809303d61b1cb6284690c6e5c740879369109a68c4a20956110464cfc4e5869b33f612844f49055141e47b478049e9940a262c51e49c3803a1c5401191a5332a04dc9d78a6f13d229a451389c3154e26bc08b8f2894df128c4f7968f1f863ee2516c40104324694cca8023003a04dc55f8aad145a29bc79589caa297452c89559958946129cbafc6c70c7159965298a8aa9771b3431c50a788d252ea786d12f214e0c14786531b88ce4c6aa44d9e9255d294e529966509ea5224272870b0e0612843bc9050accb1284a4484a32095522652984e90a02128cd1c905e95731b2c558c6b30de52a5e239962a94a7294cd1c907694a72a5c2508a5295471d4ca444a9f88e25d7a54bc4a320b92a4e0a9832294a713ac827480d901a230a411c027002a12842538823035d26be0db81bb144d243ecca84f70a1a140c8c648798d9a1a62429c4e909ea3b22411c5fd0d6a06a23eed51315011f3e42284a48f63140476845cfa09e41742768e7e8aeb1afc23099c481e703cc55c87150e061fec2528a0f0e221c0c3d18a9f0c861a6cb9384a10f36414c84485cf0bb22b1cd1e8f6f0dba08fc4b08f030aa6690447a40f38e221c0cd2687a30d6a5c9c07987dd0f6216d43e785751562164c55147dd8d6a1c0c38a87fa8f9f128454f879b20a6174484447b1a0f21e6c54f40f3955a1c0c38584a3094203cc29b9a3f0a6915d6250906b209a41bc839879b2cc903ce3888703349a1e8c35a97270b0603cc05b8575205e1c4438187a320661e6c549865313b51e66416908a8aeb2a5c24bc79b206503ce35a869b09ca5c9c3818715094225ac3b780f3152e2ac43cd905320f217443fd908881e71af48f5984712c6483c0798e7f0aea3a0a079c6bd308e050425284a1092e413c83c80330f321e6c2588a3b121e03fc43c80f31e01125e8f58963241e1af4c2384970aeb1e6c51d8a9308a603fcad286530482294c0cb89da892f47ac4b3898912c6483c4b086bd0946125c250905320c2208c3e780330ba21cac31f87510aea1ec44d7890b10a61f7447a5a4d894a283ad1dc47304bd28062c48a00ae4f1294d1886b3141d2796b938a8a938b1accd1844a5938a69344f284a5094e692cd1d86e3349f1ba434c5a3b894668e4d10573b8dd61a624f2d73b094641a4d1d84e913ca41fab9dd73b0946128482c904b09de69148275a4db49a12848145a4d938a68e4d2684eb206169364e284a3349a68e482f8501158e1b744b19a4f153d69364e29a4d34a3128c2509a51209613c48285a5189ce13f482f5a4db4722712d1dc4a3094241642739068b473139438587030ef16036282980cb46f68e4c08559986b2113cacc51e18d864782ce7d9cf2ca16806133826910b561862319a009e3f1abcac5967a9e3b26243e749c5b49a2b1c4e0c9c513822796d179a4520e927064e28a8b138216b48358f1d346e08cc01380151516270425184a10b5a14dc05b81ab3476271400e986113ca1bc49a08f690d8e07f40f68fb69e3b68dcd1d89c51e3e618455c49c1b46e))) (q (ReplayFast.packedGroup 6 0x54b2052a1802a4a82951c015254551c600a94c2a8c70054acb541d802a5682477c01511dd4cee00a933a8e33005438c4029802a00a29e7d2bf0e0e153202dc03309da016a411c1572f25025e0228822805f025c01753a7b3ee140c27b904a8be717cc97145df8d4e177a9ccc047097d4df64d491f50b8d4c861f098aca5cb540c31c52bb8f5a4d9c2ff4cb58f3a1e6c6944c918e621e925f7cbef1922639c65a525f8ec20b5cbf0524380be13dc9d351f3b22223fa8f4d2ab07f64df28e9c1592ff142f6021806f042602fa84ac16d248a109412250918b2a47a282bc3ef347140962de86630bf908d60be8234a03700541928321019e4aea79ac46b30d13ca6217842907353c0685e9008861309d41844e99802a03ec8f94e89970e33d41f78d0282872dfc0a14e2b802a1cf49964ac780224e62545c5a51c552a0600a81492ddd29a61f684829477184c82e4a17886a566a500c12f2c65272e2d599b0934716ac36e470b886a0fbc23f470388e654222bbc43b270103ce36785f8817b1b2441c401581e62a2c00a8ac7017a1c2c07987030ef268bc50b4015802a1b4c5408577002a213c51d4577951603ce2bb80f3017a19a44d186c9107e20e423899509347691405e47cf88e220fa2bbc577158e0054d2047118d9a557a31fc6cd0c6d15de00a884e826f111c11d401d821e600a00ac13708d6280456389a3003a112c388870b0e0600542458a6924ba102c3bd8291260e1f3c07f84a38f460c8a09bc46b0c7e268c00e87110e0603fca609665340e1e8cb784027908663fa011c6132055007609b89a308961c44381801d004650b409c87a3004e507a09bc0f31346008c00e81372692280456389cb094616d479a90710aee416a513c465144d2afe1fc92e494d3268c22580f30e1629a423382f32bd627bcb9f4a6993461c2c00e948894a7119c9334a49889657aa518c0ff063d28b60db85748c7f280431f4a2787f252524e1c4672981268e4e187030e221eac819471593461c5415c8e989443101cab84a0f8ee240c2500c0f30ad526fe278850b1d8515de2bb8a21149204544df49fdb3ae40224f8c6a70b7605fc2ef4715a1960af4886434b8b7605f41a588f4804f11a43818027002a1c54179832108625becc9f829093df1004a0f49e5885649724edc68d0c81271622493ce936f112ca9998d8936328b42e347dd8896497a2fcc12f3475129e06e8160894b15642ab8f0281e712945639a3d01e5129607989c5094a28044fe44a581e6129c25287cb2065129e38887030f45128622e984881e7129c25080f313ca26dc5638a8113864232253c0f30bf220c492186e9109d12864f287110e061e92079c5f913ca03cc31f87110e061e9436492430dce270c83740f3938a17e407984a10cfe19dc22687110e161ee436685f90946129ca939335105a3ca2250c9c50d6a5b0492186cd0cf903ce22687110e1603cc35a92431062549c3dc40f3894603cc4e2870308d61f7425085f90cf21b3492189b1002a2794147900913b6009c00e84a7251e20b432081eb23fe28c24d8c44d004e1c5405c94c12402058cc9f986f14d1128638587030946128405b85390ef626be20594c08fbb03cc226846b13ca17e438880150046041c3ee89ef08620bfc4d795eb00461c444f282ff067e50b419e80f3138a2b1c2fc84a3004e007425386790d9a26c4416864103d60ffca0e49b18e221c0c3d389c3108a474a4d7c9c5158e008c38889e508d611344f7843105fe0cfca1697270bf203cc00a81070fba190c35a96c10cca490c124883102ee518c24683df0d421b5c4b2813d136226bc10649b1908a26c24f7c0f313dd1f76226870b0e06128c250877b0fba14e4110824093df113423580270e2a289c3ee993f298103ce4e287110e161ee44f792430b5e1134a9386b5108603ca4f7c8312a1d2796388870b13de27144f8846b0f7227942358a0f0d6a490c418928e941f1c4438187a30bf22714229846b0e221c2c3dc82f30862289c33f8703004e1c5450787dd327e507a513c0270e2a515c92e8364941f114c07f824102ca0c8ca6082d9293527c64f789f1138a1c4438587b908ea279622987110e0616d43d189e493e327bc4e28ac71502213c83a49db8e221c2c4ed49ef936e18fe31f8ac693cb0bcc218870b0e06009c00e80150e2a0c941908155068651c4151827b06c91f3e3e789f0936f17e4d17902c92d7116c24047dd8e161c0c251801d002a12843ee491fa09a66ac837429ba98a25e414d47dd8ef65c6a31fc7cf141d17e605e8ac714a617e45138583017a2b1c38587030946128429b85350ef602e44e545f9a05e02f4388870b0f720cac48f85b5028216bc23a8ac714a61c0c25187150942129c80d896b0ef60adc4db87dd212a20c431b89ef03ee27948258e7b006602649218871250618fc83285f91e02213a4f2c0bd158e129c251870b0e0625ac3bd82b7212a20c431b89ef03ee294c2508abf0132409443789e520ad2afe25384a30c6e3a243058abea04b02f456384a7094620c431b89ef0e161c0c3bd82b714a61c4438a805f00660254990887110de4a0c99992430c7e409484896430bf208c284ac4a309424254745905920d200cc99047dd9086212c41e86cd0fba27ba4dbc0bd0e221c2c3dc832b123e16d438185af203625ac3bd882d13a2) (q (ReplayFast.packedGroup 6 0x211c50e8a0b0036273c4238a2908ae285492d4a2987be10e4138826b08fe436c47f87ed113660440bb921734f228541d14a1d8ffa06a490b9a78942b0f7c2278a4113a765a491e49cf8036282c4e983df139e0ff450a8a1d34be1fb4423843921b5287655a87050e2e1fec505801b13a6273c21c86a907be211c1fe8a1508fe23fc44d823702ee69dccec866b04d6436cb4385d532ba290250ac4572c5628524e7c7050e2e1ff450e8f9d139e210c55a8a5f1c564bc45354a1d8cd61b1c3589025242e0854aaf8e67343d274e386870504da09acc97877b13a5273e55a98e714bd006e00d8a0b139e211c50e845d08b228a4aa28a6a943b5a1c3cd8a9a939f211c1ef8abb139e29045088a5f06f20f844538a6b2a8a287451481b523c1273e357965b2da2117422d89c7139e28a2508c44f34dd006e00d89ea93430bbc3d989a12479006e505801b146e2784357884714222904227990d14bd28463579731142128de4f086af07de297c2278a41108e5b44508d65b138e116c4e7d5191495006e4238025003607b423c89cf14220f7c50e89d494231abc21c8a2913d61174d1c98e514b1273e423826f04d628dcc08969502ee0374d3d87ed244e26ac48389cf249228424e7c025003607b4357826d07be6604d388a15089e273c8ee8a6a946f211c012801b03da11e413688a3135659ec8fd83df330269c42278a36a3f7228c4d5967b0f2609bc13591fb142169ee13583a134ee0f7c508ca1108ba28a2508c6af0872273c55d9a392cb62842d3ccf9d139a5dda7ccc9cd1f3169de138826b27d9273e4e7965b908e596ad38c84734dd67f6389870d33fa5bdacb6c7ed11fe65b41d05a6f84e209ac1ce9a35073554c6357843904de09c4135844f073a0e6c3f68177104e26a48fa9531063d5b4e0bb98a8ad5f1164b5796d2b12719a437b4a378f3a28dac16da711e0669bc77c581f86a254e2bccc37d19695c8635f92eea2271a84c4950dbb05a11fa7d0c439303e6082532c6bf0d4611fccec88fd120a0374902893504a61b6c087858302bd285622e845914291bbe36386630ddd295e136826f08e63e82527c6532e41280e29b82df0a6927ce350982e93c311dc92d49d790922b0a4e6c9d7139a27824ebc9f31406295a4eac9d713a928de51b89cf07d228d24eaca4f14ca0fbc4ea50cb888a68227f0cfe121965e647ea50cb8762436c8654fe1a226436c7f05a7584ea42c2648c46b192169ce35f978294731e743cd8a38b1a316b43ff56478a4a14bc3014c9194821e74648514b9f86452a9d3c2b70e1a1c143bd53399e2a0c14858526f9e12396415d8f069f3b3e7452f50d9a162436415d8eb29f4304bc1a14c91a4b6324438682b70e0a09ac136877b260d3e763f98ab4992328bc2268c911f3a282a648c71331c632448194f9d889a1124009802508164ce452f98d113d5274e38a8a2e939b274c0c189cc940705ec5014f9b934e26ac4678907311a107c23e45cfa74e173a733c70d003649ba732c4752c8d27ce0be817f13e5398e7318e651f4213fc7cd4e6589da13cc7ce4e639cca398c2738e6694a31b14528597f8caa0842528c5432941291e21f98e493af291c1f283e113ad291e4e983e914a10a6e3a6829a943b09b4138997e942728745098117148d23b61ba92f9041223b2974c8fd0d024ba250ec1150232287285bd0b7090569c68199a6f860a4002d36c42507a569ae2148790b143205cc984e2b87c262821b0c46d05e60d24229843106be0d8471580f9020200a2d34c5892aad699e21a83ed08f56996057827d05c1698e3af93fe96271e743cd8b1295a716ac2c98ad2978f164c2cf8bc6a65b0d249968342910f053c44386da9d87214c76140598e3201643ad8534b0db0d24c369508b4c3005c0068104acf359e41285a3d802e0034d1e5a5f833e485ad2ec6ad01ce6762d2dc6a711b96966239936293ef27dcb175a5789921602d28c1b90c9a0c3ad26c473025e0962d25c69f08ba21243d0958cb48b11ccc6c5a41a40e4bb2d1ec6cb283204ac12d5a3b8e664a1a2edc5db11e968be32686d8b4571ebc2b559f7824e0052cd5c44d0d665384cd58244b3cf097cc0394c2b3c71aecb9059d7902e204c38c59b18c9a5a9acd5d1a52e9e5b12ac6c43b2b1a1202715c2f306864964715831eb3371b24426846b107965b60bb889b302125663658958b2a312ac2b0593fa40a478ac98c6cd107163663659363002a0972c37d20525d9578635995e0b0bf16b437b540587865c1a90ec0310576017490e940486270c4c18c8430931f525c3ed88b1131e203a86dc3af0756436abcccfe1075a3f2abb2c0b1014a00a2b2fc03309fe0174b2f574f819e012400a574d84be5d162128246ae635cc4b0d56a385e65a8c933409180f24b0202cc7850eca1c62016c059005a0242b93d1bb08324a5a2f6c43b0bd95c8634e86d8933360444cc9694a48b11dc922571b8d8e506a452c6bf114a1b5a9a8c15526a15bc6749881eaddf1e1c90cc0d30a99005600a9218add70054d1556b7802a679ab32c01533c5590e00a999aac830054b905633802a5e62ad0c0153261566e00a9744ab2f0054cb65583802a5d32a99c0152ec9549e00a985ea8330054a0c550f802a5bbaa84c0152e9d513600a944ca98b0054b7554c3802a5ada996c0152659525600a9582a913) (ReplayFast.packedGroup 6 0x5d3e3628aaaadd70eac87656b7816e08b247bc8f70d5e1aac4fd48f7893e127434588f71146219cb5b8a8f137a604c4ff56b789361274d158578ad271b144268a76accb1e6cb3d49f5909a27d2b11c79b1e3d581642686f2ab7b19d44f686690cde56f455e86c3156e127c24e9a5aab7b19a4ade86c50d862a92adec9430c862af424f849b0372185aad9c5830ded5686367955ea65f112499746838232116c2ca86bd0d064a74848841b2b7a2582a53c31107190e6e3f699e084c3271c13041a5ade6069422894a706220e6a7c6cf8d1d6d257e4af8e88939b039c4e69782ab07212cd055533908e4b82a93c49d093e237294bc447252d1a1632995a50bbe26a43428935149d543e22980ff24b150d6a1a83e507d236f2a1acbad07c22f0271ace350ca239422adcac3286a036a252c55b094954260c48ac2a98b37743f98e5292330ae4486475580d613a43aa89192d25530e3658a1904b9525621b847ca91311b41ff9604a8f72124d3c5095a12a1a62a32d77728f5518eb7b847130d22b1a7f2c60f0c163f92a25c2f901b5506601481a9035e03e4ca04fed86a256ca6dfc47524cd30c62d5962297533f947f6860b1fd12d765d48c3116ba060c5e14c3182f605fc62b4ba998622ea40be8dbea3a70564020806d267e1c148e953bb843a0f1c20948778fb6512a167c2cf10ed004e00998f89c57004c7154abb80262aea9d3c0132e9d4a8e0099a3ca543004cbb2524f8026675a02cc01300b147860099a44a037004cc6c436180260d8274cc01333cd399600999aa9923004c80d4ac380263a62540c0131501005600980149537004cb754a7d80265ada52fc0132cc9295e00991e09473004cad04a358026560a517c0132a65286600995269427004ca0c49e18026543a4e3c0132a1123be00994c48f4b004ca6147198026522238bc01325411c4e00992a28e1b004ca31470580265252137c01311dd09b600987188053004c014426b80ce4eea012c68d04b9004e012801304d609b49834025a74e004a010c1fd040e39b200dc5d500765192009c01b0026670c3698a1280272b0c517801b0e0a670c4f093b508a2004c51a99fd078e1c32009c01b0e0a670c52f824b143211dc365801304de0094010971d30da271c54d87af2a991c16382871304de006c135871714621e9451c90329427297cba447179cca640c7978a13138d09c635995f88037006c648844b04e11c36368847714ae1c4c3868717146a1ee4208924f1081275e358867a803729f400d89d700366a0e23c9748b48369049705a7f8f3a69fad40c5930f66048c341995aa40f4bbc90391dcb4ff164c35092129df71ecc43644a5894a3bea078c0cb01e10ca619482408ab7247c252855a948329048085a7d8876212435085ab34f71e7490959fb909267ea50cc4330876278450c5a798d7e5ec2d3bc6a1212169c6362811728c169be2d59846b4731a84aa495a4b45b191497959f7889e3a4ace1c44d04e166fe9948698941711d450559a78d4e60bacd2c6a110925632cbdc5bd0cc618eacb6c1231695657613f969aa8d351a40278602b1f34a8495558f38c0e670ac72d57b2bea20e29c9c6692725638e1429632b1670ba402282e2a90309ac01482f926765204158429f8e3e0a7a43ec061019621f2c1cd2b305d104e61af95ec826b01d409c8134b01b1bf426041398272095ccd3546582ce5192bf2c6ab0a861a2abd9c00d25815d1612d82590d1a5d12bc8c5e30d31521e1c99486a7f700cc28193faaeef004400681f090ef011443b575d8dda14b433e574b888a211ccb48828a5d31174423984925d2596a688c6bd0d763442b21c6cd2c855c6e21d975aaadb5ab4ab652458da2491282bc43520ad08d6354823490a713dc42956df89fa6032256c4fb0959590e0ed98f89d371afc74d46ef8d621bba683c0431a0d54d6331971aaa63112cc514abf88ca2afa812c6b1204952a610a94a880cb13c4032544d885a513204bc737012d4ece28d9412a4b72114d164371887a0dc2181c30506054946c03974a875324141d443bb88da0eea924d7152fc947eeb7c99bea3c31144b2150dd8856669286dc4353165240621a89009f3b1cc4c1c4f99888a5e42787c6d132f5399e39895349c571b34ceb883c95774ecccfb942c926f17042ff468388b61a04341857f11b624dc20d96de90ab215436c4ab5b0de2582138c26f04e211ac2184a6b81ce5e5a518c4531461297e4238a7c81e300dc078930494b316b433a934094971cbcb2f4a41a1ba0af48aa4a358e1a1c14c7198f301721de2514c5ab08b21af494e4a1d88725d7250ac43f2c5d28467878f170f963c4a505c6c9107d27ae2e494fe93ab168cbd997ac93a71bb481d49cf8b56682a4e6c11524a11fc635191ea8fdf164cd0546fb8fe21fbc37d401b939e006c5058a1513aa2734423826d04e227acd378a1104d628744e98a34943b10e422c98ad32da436a4f5ca1d13d60fa45354a1d84da09c4d378a11884a206c1ea49cd942a273c00d8a0b08f21c1400980250e2e1ff40d489cd143927564e7801b141611e43828013004a1c5c5148a110ffa06a44e6c9d5242e3e744e69777146f210c9784a11942a282c4238a10945328544e7801b1416211ca988a1d8e0a004c01287170ffa06a490b8f9d1f3128564e7801b14161c1400980250e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x17744de89f530d9123e247867a8bbb126cc7c89fb03f6190c2be86472bc227e22bec49b31f224fcaf08a06893727ec49f81fb0bba2a1ca4f85dd0afa27ec3548499093e547c24d457db0da27ec49f817d0306279cafb8a5a893718542ee893f30da15ac3d789bd125e2a9424d849d0afa1b14087942d144918562ee893f30da15ac3d789bd13f6127c24d849d34b624bc2bc8aa48bbb177430a86c313f61aa44f1986c8c2b27ec0fd8647151117760fd8a8913f626f4c3686470c2a61b4b62810f13f6126c4de849d234a06d49e686a90932127cccd88050c36250c49d85dd02fa060c4ee95f714a918562b5999b0f5e201430a8a1e93c7666c40289e293f72a5453f8ab7109a1ac436486f50de6190c49f8abd0b0627d6ccd88050ad61ebc5558615893e126c24e86c10af258b430a49e3893e126c7d049d98dc21acc9f394e30ad64bfc2f7493fb0da27d44fd8a1b13ea19ac49f95bd13ea198c4ec493f93ea198c49f89d9944627d4331866b13c661b424d999b109a4bc4316862914ce06dc7da493f9436276435689f50cd6190c24c849f0bba24fc4518a9113d965062c186f495235ac450d49fba34a18b4ccd49d9943627d43318a910d521264321849f0cd627ec4ec58f9909a61b250dca0d2a2261b24fad86d0d8e27d44268ab093eb26f4c7c8a9d152a07ec24c994132f6286c4fa597ba0fe4164a858085097e421c023850d1d1565064de98f9153a07ec50d89f8937b26f454e58f98ad6210c54e86c70de61bdc34d85830f5e126424f849b093a1e6c2b0892315564a2447a857d0d8a043ca168a2ab0db2a5453f57b3acda1de2787d42d29963c3aba7c6c732f52a5654a8a9cad27532c31e558b89b64b0437e800d098152ce31c87690749478622992a901f2091408091e0a90712fc25e800d29054c6624c849f2b4a1fcc98c549f8c8e2af27d0d5272965248649085dc952b26f4542c499093a2a5252bc79b108e1aacac64a4daf6612fa4dec1fb0b3626f250dc499093a588a4dec589150926e63d7959e927310ec4238589154107ee0fd8a2b137216b436487ff127211dca169807024e26f452686430cea2adc55e8a1b13da211c50689f10d66295c5304a4d937217e42d6893928421bdc4218aab141a293454e858908722a863d98856937b26e436485f90b5a1ffc49c86692c723caca1086f7108628345268ab714da27b422d83e91f4126e64de85831272126424e8aa113722a5621d86ab0f36211c54a4aa1953a2a8449c535d8d66114c95493a704892a8621d86ab108e2a82557c719096e58fa50dcab713da126424f86a902fa691cc1049bd939226f43378a1b127210ec0fd8ab70d4e28ac5068a8f10862a8454e4a1b8cea19bc3218ab7143627b2550c499093a168c3cd8a95ab16576253cc34107b929ce1ac83fd2bc526f60fd8a731272272454e89bd0b162aaa539ca2b2842283249cc939139229fc2d68a73234a06d454a849f09362a84426999b0dee624c40286430cea2af4b498a790c352a8654a85ad0d5e29cc3658a7f0ffe46940da849f09362a84426999b0dee624c4028643155e186c360949e952b4d7453f4569934e249c2b44a1b8d5e126424f89fb82fa691cb58493993f629fc49c93f10d66283249cd99b100a213436481fb0ffe1bdc32186690cea24e40da93b51446286cb499a13127d24e624f849b12725a4c5488aaf0c36250c44d98129273127c24d8939127e2504451861b30262a52b49c6af0932127c2ee95bd82fa27b2a8fc93b0bb9527ea938942a6bb07ec5158e6514192a3e36586b30de929e64a0893893ff19bc37949fb94fe2aac2b587af109a160c0fd849b093a27fc50d8e652d8a27ec08786af0afa24bc44d95270d822a54b5f950b13b25ac454849ff8ad61ebc2c189ff14e707ec51549ff8932126c24e96c5021e1aac3cd857d26ba15824dec499093a5eb4356951e91ef241c25048afa93e158a0fdc8af0b5a160c0fd95bd137a2a3c4dc86c5022e518453995e111ed26f645785ad0b0607ecade8499093a1aacc3686c5137a1e6c2b0892b1146604caf089fe915f07ecade86f68d17127c24e868b115e0942340c8a7113660820fdc8430d02127c24e8a790d5e111cb49845d2e9e23d446e889911fa229cc08965703f60942b49c84d14fd29e6ba78a78a6eb1acc3784a79909a210cade8a792d2663e49ba89f4b1f31b2421d98f90ffe66aab49c49f093a160c2d689b932825a4a53cc84d108629e42c1969308ba518408b8a8f33871aac3cd958cad2761b45394a79908629e4a308117155529de40d93a88d031a04ceb8a770b5a5a4c53cd5bd0dee1b2442686f10ffe29e435998f9088e27d2b49d5bd0b5a5a4c37b4a77b3ae29dcce199e70b12165c4dc59e7951e168c4de4a778d8a277454789bd14ee123cc5589feb3af56f442186f70b0616b4ba799c3b0da29cc4ec848f11ed61b624c849f093a1aac47a89232b0d1a0634088472b7a1bdc24c849b20d2143c82c46818876126424e884330da1a0436289dd151e57643cd89a7124e15a42b080dd0b06168c4de80b702c961b6421843b2b7a1b24c7c99ab343e16b4c3686ab151e5b844dc586d8876127c24e986cb357127c24e8a9132831aacc81c79b11e563e624f849d0d4e61b647a899f30d9636605b8228b0db576454e5765903618f20aec0b702b9) (q (ReplayFast.packedGroup 6 0x58a64c18d5cabef31744c18c1a9c0b0fa470255d593b22d3c07195d50f5257dc42386ab0f36260cac6845b1a4157deb7a8d4cabab57dcade95d52c1b117422d8c88abef2d3c4239586ab7b56f4aeac43b108e120447f920f2bb23912adec45b08b230a46ba8abd88a62af220dc1190f66106a4ecc9d9169e31bc3578e453026039c44f89270f365b9c72649cdb026227c49380e70d5e168c48f8da519a21a1c4e6491f8f366022252c4a5123d27de362811713ed561ec558e44aab762ac6f9521b8d4e1fcc415441b8f36168c42b87d30836106490d552d88c206dca93c17d33d9547e8f8969493b3038c4ec8e26aa03148c2fe549f822a045c6cd530d8a6a1da4a0b4d2da96219744d64bd7a0b228a6376904e934704540a6887f11024814492952d2f0525ee2288abc8d071abca9d40e381c639521b8d20f06e24c32071c0e317bd195e3288bd681c72d3c2d58d2d169e1a0c42486a12cb62884d3e925b0f3a107c1f983ef134e26a44678989126a6234c4787d71346038c39182790e8e195c4bd46839a5a1a0c6ae8b4f2a021a8421d88491452212471d949f1b9128a691d8df3145238eaa80c43b3412538e35e8e4c8d071a0c5a7549fb4ee0fbccd74683a93e364c3418e3aa93f2124350879b2b1a51ee22d8da49a5b34b4713456381ba12a42b1468390961ecc3415469af0248ec0f854018d7a3192696cd2d1ca94d8e3d6907ca6331af45e85317888a69fa94ccd5d339e3912903c5a125d534b669686d1169e481c2ee8bdb0cf216ac2da906aa40f31bc7268845169e69dc4b1889b302639128d8d7292de1428e2209a089a5b39545a78cd11a5a1a8442491b11c9934b66968e269acf1af46634d39887651ea696ce55169e359c66886bf1a72507cab088431a5a2f2c2d5879b2e4e045c5e84d2d9a5a1a8490392991c0934e635f8b4f21462d3c3508d2d089a1afc23394c10922210c9039a6f253234e2696c6bf1a5a112cab088430d4216ac36d8963130e31ba696c6bf21461a8435f884534de306c2d586db12c2258c902889b25de54ec69c91ff1a5948ce5ed8679205d359e5a786a119a21afc91993170b56211436d89611b264814d0492ef088235d48ff8d66a62f61845a74dad988254ec6d652998d7e16acd37844d1aba0bcc1dd810f2e4e1e6c7224a9f85462a7c087960ca46761845d05207836e16ac2ba50a3b4de2e4a4ecd52329c61acc364856b333621349f895e125fe2764aea86989f4302ecb274ac5a47a48cca4a4abd8d6653841228049157711bca6180cf26c52ade23283ff29812abe36287b302464bb495c9a68955719e483f4a878d422a1a552c45b25392a762c99846952b047442889629523018408d88519136483c4284a8988c6164c09191ba950f56d44a28a4490a3068c22386af302208e4aec8167006a214253fc3df2f1529b6145950128d1298e53196bc94c310ec4238856945716fcc52442191ca234c22c8297084128363b48a0c89370cdc13641a39456068c24d86a315561af4a939a1894b711c4c134a438ce65ada515c8450935283694c808913db01e4211468b87f261da24fca1b04bd127621c81c10d8659e224cc471102a21021aec45d33b10cde2e1835c83f7211cac641e58f66118c19b41a383f62b1450681e50932290c24e89ed0d6a190c32b864d151229fc55e868b0b7a1b3451593b5285a068cb228aae893b290c35a86a10c86127c24e927f27ce27b432b864d15122af42de81a30d9a1a6451580d30d7e1c4c46e84d7114e557c97781e914d9290e4f68653156d1a2e42486a1093e127435f845d11ea1a2c47e8203331128863ce974a8ad311dc55d449989322a7455b92a72d82584406e8a7f0d4221242b487a1148512660f28a9d0b96296c543849914422984795844114562a1635f9a089443172c0cb9055295e288453f449983ca172c5438651153a1a84321849f093a1eb4aee8a8501ba126454888f489331a8424c849d1246167c2b145e1a62e178252dca5b15392a4635f8a2a950f2af43228ab684b3479cb088427084a03ec07a8258950b58c40ea81972bba51f411480cf25422a2251ec19728fa577456181d9013a08a20d1c6cf0b7a06440d18a072c8a1c6401484d72b41281e36785bd0d6a096cba694010e3127e6229955a93931ad42de89c883cb281c0f28a0c93bb1afc90349c98cca18020f2c1e5157926f635e8a3c83cb126c35081e50d7e549c4b188450daa167c54e41e5893626f451589c9276a07940ef942d1586049c30a8ab715561af44fc86a1340e090453f845110924c6453049bd893627743508499093a29fc5158a9d0b4226f436e8963124a561a4eec9dd0935299e23b881b2fb5277642489dd0d7a2aaa52dc59f150929562e281df031e428a512c5930da9268e42589a28ad3126424e8569322d288e0e681d715850966bc68a1b1426096250fd745143704ac0938028940f126c35d849d093e1a84422945093f305dc4fc49fb88e6271c12c49f98932127c24e869d124127d650993b493cf278c23786b504b2097c0ee86951586156c30a49e3825658a24eec6a1093e1274a2849bd9086510249fc6a10db124ee35088490db1186e1ef94c08c2b1c4c9f045dd889a11a474c457d88d200949f3449b83f62b12247c297076d07eec3689fb0b9624fc0fd849b0bba281c247857c8bbb) (ReplayFast.packedGroup 6 0x6bde7ce92dcb54b0ba4d5282e0b5eb0ba4170873726016bce13f82e4b21f1b344bb9291321d6bc637f8290b3f310c4c7a99270c7555a6ab48ebd0576437aab4c2c533f1397e179844b2ad249ea0f9c1f31cbe39dc1048e7e897312e4a7a54498dfa5122ba8d45320fa17648274cef88ce0bcc225927b35de33bc3d154f5a9ea0c8a643c27b2ea2492a640cc81190d6bbe192873d063d68662de9a18b5db1af485158f5b1ea10c2d75c029186a036a640cc810d0a2daacf7c119022a332aae0c6a30ca267ba415d5c110550e0e1a8817b07056ba628685011d896b26d649086b5cf048ccac56b1888e215a130c6cf03aa0982527ca4f12665ac255acab523d56b96c7c9708b5836b04b4c5ae3a0b251cc8084b1788b2116c58b5ae18ed21d7429e51fb897a1cfc8fd5adfa49e64c2d6ec5bd0c6e01f49d45adbac9a02eca814d7388b2116c6b95ad98e324ed2d6bc75f0c796b5622c845b1af16b4e35e85430b0e15ea4a2d5a5128a47aad68c5951ba96b3e4b1889b31623332b70c4352dc16b3649a9a9ab5971a8c34e8c4ab59313ac8345ac78c7618dc0ec9410a96752cca165ac58e860c8aa59c1d50d9e52cc9c85aa58e6e1de28c9c62935493b5676a804723256b0e70a80e718a16b0631693b4b57f4b84ad28d6a86f3258c4b6890706f16af6453920511fa0de2d5dcc8f195a1a145b85ab9a0b641b427584f9209a011c73e5ab7896e14ea576c04724552b56023805104512b265648aed15aa05ec5925ab58a7a14dc39a84c4b5670bdc192409b85e6026ad58c6fd09896abe5a68b270d0a2b62d56c84f20fd6aae35e9a68b5530c94191804f26754bf637e87010dfe0d9497e5aa788a60912cacc6bf32b16a96b7b94cb08456a8e172840eb54366bcb84c6d32e116a7e3c59a9181ae1532a1ada91286a379ad4ec6531b456a6e8fb86dab5334c9441f5a91a86a6a42d4bc1e903c200a2d4ac6d33527213c9785a91976a0fbc6d85a8f9b9a2f343428e40b51b0fa46ff5a8ba8b20f72b88cdbd0fe6388a5a4c84f2e212d165a28587169152163479484b5132c9cad28b4cb50f2d343f98b26939358fc9b389c8ad9710bcb6543dd86b20f72d42c339332b51bc29d5619ac325b7ccca9188b4ff4cec06d5a7981f269e2971d2e3008614ea130c47304c11a160bf8684b4fb194436e5a7982021c62d3bc69101b55f7617997dcb4e7170c3f55a47803e1714a7f57dd88a65f72990c435264164ee0ec993a986b03e461a5a4583b218e40398228b47b39243298bd4b433114c34785c523f2091408081aeb4272dec3858c9ab3fb1b3c239825f04ba077c4e359e78b2a168470659d78d3a1a7c65e579f8cda5e7acd7c5950b4238facd5c7f3197957d6abd95f51e691736b36943a8ac3150c2e68560b33b3334cbdc7f3193564ee0e78028b1f3167c5a358bf839e062411549e593ca5d9ab01c66d2c0562be99d8430ac0700a49509602b1371af42c39a38b0db161c59a54f3863e0c8c39894f2b03f0f94c0f5861aa0618eac13d503275121ae35f886b34e560265ef85c71bb55fae00c800d035d5f6e08b90b6af170d7c1ee4c35820200a2495c439086a30d2468c4370b561a7c074879f2fb65af434385671256241c468978aafb710dc4b1896d119a241cbc5c30b083e6122bb0c17f04190c2e074879f06154dbe3d9936eab230fec13d83591d263ca4ac897eb05ea063c014555b8f6669a21bcc43b06f2595aa12d78314f93816c3893249a9b10fc11c4c898e0250924f7c06f03e92736023823092a7556c1198b4f12a604243d482331a9a2764781495399122734233955b046638144a9844b05e6576ca0f89ef2bd657dcbc586712e526984c2980cf267e1c5ccce572985e6112c93d831f0e7a526ca378602ac1b698499e55f7a9de626a8f0c351315d2736aad8b4f23c2273472251e19c0a32248f08952aab731bc7028c8912a657f4b6097452e51478623486cb0ad662fcccd4c899c0a254c6448b4f23c2389c7269a7119a1478671395452bee08cc423955b08b24782afbce45108e3934b748c6f10fa3572adec4470d5e1e6cbb095d8ab0f19c4d0f4c89af1a32247028e27169e57dcb0695872b795836b0699c31c895e364238e269913254c70286c92bfa2d3cbc591e72c221094bb9813b19123cbabc5c7ad206e5d16ba28ddaabef3534afb89d92f2d556eaad8c40af07114cc9d5377a47a25d69bb8974ae9758a41b257458fe63942b94d6c12d6d359e35f8d66ae4f574c34c495590ba2552b78c6a10db6527e4a295b4998f11a4a604c89a93e322408c8cc6a77f4efcb1a56e7a98a5ade3d690369a9b353407480e7183535366a680e518b938165a78e052e1158a6384870f2bab1ee4b7b4e43832e08aa702c5ab1c8527663cd879d1a9926360ca8101340d254e5ef89d9108e38144ec8b4f2c5239123fac7f5131a254a702c9d91c0a5752b16c175005157564238b4f2baa117466855d58876120447e88ff240a483caec8e3b2e0632fa702c0e32baa2764423887d169e0bcc63786af321a478422c8e05090623fc44d97ad1b9267dc6f94e059c0a48ec6ed51e1838a391243ec6b323c1068e0d1887c8df7068c37d499983462662132c1a304c9217e0d1885e90b3068c42c400b8346002a4aac1a312a925c60d1897092a7068c4a9485d834621722fac1a30be9))) (q (ReplayFast.packedGroup 6 0x332c26386bd0a86291449685788daf6cacaec41e98dae1a7c35f86db12c2481445281e917466c74321869f0d7e1b6c4b086cd360a206c3d78a772512150c2bc84c7353618da0f4c6d70d3e1afc36d8961240a092cdaf88a503d22e6423592012bea2df4670d02f361a40b25becce116f92e6635f8b9925de428c6b04b99a1462e6260fc6bf36864bbcb328c1e83d3229436b9b050f5e206c366869f0d7e1b6c4b1920f12c24a24daf8a770a866aac2bc810f098e35940f481e128a216e431b99e71586056c29781609acb4bc440d9b05144e18f4d8a99e70cca1a3c2e2844d048e4f9cbf58ac294ef428c8ff8d648daf229436b869f0d7e1b6c4b0920525da118c12881b514ee190cd1e86cd08d616f49d4990f0d3e118ccac86bf0db6258490292ed08d60074416928f31fe6d1253bc643347a1b3453b46d7b6be229436b902d0d3e1afc36d8961240a4bb42319959021e6c143d79b3d324e6d8c8175b3d92ce2624d9e5b638a5e056c07f8d58b24f1afc34f86db12c24814976824b368a112c235848b07fe649cdb19b0d205d6c7635f9b1cb1f356d463f46d78d3e1b744b0920504961b5cc7c5b6984fa62e2db3c157333d6d96ccf8d14b657111cd95478f8f1e1532db1c963241e25849028be325da59946024be3acca2f8adb0c7711b196d7e36985af20591b5e23186d6b65711045f45aeb9ec207e47d859e7acca30b2cf1c5af20e94d2e9a58636b2e31afc5314b8f96c259445c7478f8f1e10c29f9c6bd14892f16cb893f3178963e65ea8b7b25da2e8ac22c3e9308961b6cf3986cafaf4cecd755591889e5642210c3e70841272e42589caa62f211498b4ac5908e2b1224ec4610939247e355891ea3a7474c9d0546584325192525c2bb1495291634f8a448bdb211c2f6426580ce0992a15c069285529fe4238a7ea3276cacbeb462b8c56464a1c1c43f07055fc6cd798f8872f0e5cbf84e43880e390ab65c44f2d95646e32299e2953b1af454e495f88f2257a0d2c42f03494cbe232932ea98711bca61429f85820a7a4f8c64913e1613e422984e87930f24c8d5b5d85e653a2a02c2d328096d6ea0f82f308ce112cb9543a9886e0ea27cdc4371f3501663c28058acf31174b3c49c18aba2702132c75704c950ae3ac942a8367111c0d956c3908e5b0a476c2c711d9050e0fb8142b6b30b1ca6c402f8a0600ba991c4f326456d5e22d845d19056d561f48df6b697161c6655b4981b600a2d9fc6a308722152d66c3e9367d22968ed88a4b0df05eccf656abaca234fa91fc5931891296e2c9859f1c19229652d884b1b0a296c425923e8daf1afc45286d7036e2584c378dfea47f385491f8aaf1c3948fe91f8cb294ff1e6cc8b4a5bb69629fc35f845d359a1a8436d896112da48144838251036a2e8cb55845d0e1666241ef8d7914b635aad66c6a1369629fc35f9b48b53716e447a4a7fa47e330c91f8a7f19193216d0486bd190929feda5923f14fd684e36d86dd0d7a194c6624a7f96f61a7c53f9b4718fd29fe22d8a7f2d9e6b344824a7f98ee6a6c21d896312da483c4839917104e684c53f847eb68f116cda35b5388b666963cd99a4b6a30bd417b854cb69f56d4699488d911a002ada5cd851c2a48fc34f8cab36961b6ada6cbed2a76323ada5c961240a32cc9768e1c99571af435f8caab5cf118cd735b398d3e1a745e4523fa47e212cd9c8d97367248fc71f86bd0d426d2621d8aa4b68f1e84cd25b39b67248fada2cd59339e31a2d9cc6d3109e6ce40865b43acca2d52da0c45b30916cfe21c98aca47f387491f8e14b5b3258c44d9978a47f1a8491f555781fa03dcd6c523f8d7a1b4c4278845021a29143d7923e9b6f05f46db523f92c24a2491f9556b67b1e7c3e95b3b8e320972d9cc7af14c1591621b930e940f1b3c2de8a072c8a04ac0aa861494ab111442b4a078d6a1b3c50380fb2e99097e3678a5504be03ec07a8a1b0e32096a12fc6cf14aa068450f87191436097a0d0c45103420902d89ce1501d23512d3bce0d2be234fac36d86d1665097e12f842d34ee5d32ce0c54b33815f3636697cd10366c4ad9bd8f510f16cd633293a8b66765b457c5b318ebe18dac99d933333d65b6cb68b1cb65f428c5935b2d888e6822d95d31f28160f0c31e50b3859242cad94c04709896bc60d68f70b24f112c36695f52f9a206c3b3977105625d5c3dc8a27001a6bc2c57d927315d5d5ebab87b8ad734b44b5c8320b5cb112caf75aa1b5426b92d93c7b3355564f613e9755327a0b82d92c115022e367acf7d9ef1b3e045c64655578d7a555ad91d33b063d6c8639c83a29a0b102c6825b1f88d638aa37cc44b0df15d5e17b97568df31be418f5b1da5de35e2d8dc219042a0154c9d5b1986ca10c2d8bc40b05d16c56366882d0c810d8698d82ab06c16c4e1a083d8b62321848265b0f823231d2c99d933260d6c36297852d333d6c2e98f97d72ecb076cbb25721aece289a670cc732e42338291bc731246d6c26217817526756c1e347868d0c716ace9e29ab2b60b1b34be645fba95e17eac5cc4692d7e58e4209848a9a0b101cc5c45a78b2a169c6825b03808e010c2ff5ab3b5661ee2d80c06f00e6557ac9ec041001a09f44bb8323327a53d29a5d34b0c716bfe26b8080b5fb0c94d7787a2b5f74acca8183d8b5f314dc29e804d0eee131209cc1e10271) (q (ReplayFast.packedGroup 6 0x6e1e5fb953b192d5a4612d969102b56df6097985d349934feada8d3eb4a7161c70c59a392c6483cada8d5cb24f258ccd19926b36331a44de8c1cb2f329147264c11ade23042c0fcc2d18de6a545fd52998d3e4a64cd889631136607cd299978b52b118cd28401d803a6df2329c8fd309100763458653370e00724eec6a12cb503ce2ca8df0803b6a8400e80f33716194cd4a8cc313ba37da650c45908ba3282d4ac68b35296e2e34586531c296e2654e8df0b70f212c70a5b858b26316adbac96311366dd2dc1cd3d153a3832dc0d20f24b56dfe13a879d21591a2e3459b7d8ca62f32dbdc08d07d6083a345c01d0d1603ccd50468bb542476c00e868b02d6194cdbd8b5718f96dee35f98471aa11a2e8ed86531986194c00e88450d7e1a8436d896112c648149778df711361a843459b749b5736ac2e38c3cb6f32fc4a9d8c92b6ef09d41835b7598c254ec6e65b7399865bb46fb5b7190962f02bb0c3e52ec1575eaeb8ad0990b1e7c6425b6f88b2295a329c653354123a61f488e8b5db3784d768da8961b2b7ca9d8b0c85f76a7c17d854c8ca7194c36785f900396db64b193f2b29710ecd044c85886e652c20f8c8496af2a7466546538ca62d5c5bd559dab3a2782dadc27521592e3e5c7963a96af6a844228653219621145e386bf36da1a7c35f801d178e1b6c4b1816b16ae61dc23a892505e66d6c06e96fb0f2658ec5ea4b578d3e1afc36d89630896261c8518b56b6db5bc45cb5b6b972e59445b35b63978e1b6adafc1171c39194e3299aa095e32b6c0778af0b69b114c07f92590f46114c17980ff35dd6d0e22980ff24b21e4cc8b42fb85f60d12d9ec129025a00a2d09c6bf12c248149778de69463114c17980ff2d6628c492c9aef2ace1e8c3c298f0b2c35bc48518d26aa1f12acac4532d88da114c17980ff2a1e4b9cd77932ca52f226c5f6947f3699194e32986d3309e4a5aaebc45930914dfe8fb96bca68b128460752978ca6432e36997489a4b171c6284b7d8082030a452ce8907e24dfa329d2970ca60074452996108ce4a3c0b588430b3e31fc8fb92ea914b54a4452492d8f5a1a7c2cf879b342624b484446538d7e00742339297251e210c34f9b3d02d6194ca948d252dda4bbc5be995f114d34962cf96f11a75194e00e929708ce4a3c4219b3d02d66c744528d250ca63762692c6bf0d3e5bb48658d24914b119ca6085bd0d6a67d49a2887901ea575c09684e3068d05ae22682f301fe67b404d8a31114a33bcd03816b04fa04b4a0c5b3da3fe6a743d49b1d365732d48195b1d8d7e428ad4ed1ff156e6a6e17988a4b47b31dc13a8c7ea68b1134cfa9345158567b607f9b5ab34725844b1920511364bbca9d96511a49649e44d9926b30b298c63f59458b3e28b2c93d53b2ca231e2c0fd53b2ca234c2bbac1b708c261ba94bc845003a5dd48fb91db2de230743cd9296aeeb112c34f91f723b61b6c4b08963240a261c5fd90a325de30e48ff8c44ab77167c975559d8e1a6bba98bc7b3262d514614b90d6a6a31e6c6538c9b0882607caec8ccd134e653ccfa88cf2b7631fa985c651347135965da8351175933862448430990b5944077977494ef06d4cf6401d908a0072527c0ab05c9229622680ff14626514d03448f89f241da106c3eb091d0076d50801d1b2e1a8400e8bcd114a00746428e3f198611a4367825d214e077c50d820d0ca639048f58a9d0bba258c6a88c6111360cb42e382851b99083635e86d912ca04f423486cf04ba06d435e86d3153a3544225955709160f7c106820f02ee020cd03816518c216bc5278a771c8132165448e3e9733164c65d4b8f81ba67d200ec59f003a6a822b3c6870f3e159a5becb970ca6356a2bcd355048107a60749984834f2c54ce78aee803b22940d381e9003a113464684690d9e097485381270e3203ecd03804f2c725d54daf80ad04be62e417294f30f520e4ec168d22834f6d7c45281e9003a069c23486cf04ba429c09386d317460e4c35b8b7d353a40ba1c9cba30cca33820d3cbe7088e321200edb5f114a15e40d3844d003a11a436790a7024e097412f8e992982043c38c98b9015a03ecbaa9a0702ca52a4172852d072640ba00ec8a5034e11340f49b5f171e190ccb085bd329e4d1435a99f50f521e6c07d8ac320de4d4426b86cd10f23cec9a592ff00392e3e0f49b5f14ee1b744b1920f0f364c2c496c963124a258434f8ccb23ee567466641a783d26d7c452892d0c862e64853810f1aca069c1c9cbe33479069e23486cf04ba429c0938719015a12dc23486cf04ba429c09387190d3e069c4d491f5126a1b6c35e8b61171e6044225955702ee122c301805507266da26b2c6430ca63384d1e8c6d1ac31af4d964ce188d21b3c12e90a7024e1c64056869f096e069c4d491f5126a1b6c35e9b4518d2555ca9d98111baa05dccd14be38d7a29143d9896125126aaa0d3c4690d9e097485381270e321e6caec9665261611043f68c39034e180a5cccbfb0f3647dc94b492d8af207a4daf88a50da61b34235892d214e049c12e8a770d6e40bc5bec62d0c46138c79a4a778cca40ba496c6dd12c6483c36b846b0dba258c907920117c657d4670457983d26d7cb1c86cd360a206c3d785790dba25844b19289124a332c3d79aab021e40b4817852f02b603743cd963a8af3190ccb085bd0c6e) (ReplayFast.packedGroup 6 0x1a14db685c68c3705ac30d4a45aa7632d4b3d461b803a291432686bb0c364a64cd84a459ace2bd4dcb8a4495eb35545318c648dbb56d45f2461b8d3e1b64c938963241e6d142c398f92dda30422e3cd55339e3192107c96112c64a249078c1f33cd05ae30d816b041e1b7459d844f003a03fc2e38adda76a50b4bbb826f0481171e00e80ff2de666342e3869f0d761b64d098cb28dbb186c0b5820f0d3e007436e895316521934b768af508ee1b449da98072e2a51a4b8e46dd8dba11dc00e8add05e604bcc2d842295bb1b7400e86d3109e2b6eb4c8a2d9c0a043236ec69f003a1b4c0f78a2d0b8e296c32686dd12c6213cd189296945b1a7c2e3864d145a5bb4659420f803a1b4cdc9820e936300743699b92841f11ac227869f003a1b4c1078b4f0d76193436c8963241e26c456d82f330ee5edcbef838d2df60c7c20285b52fe24374a1e9a6115ba0accb9e4adb803a083c4d8869f169e193435d86d912c6483cbaa86d108d6113c56d840504f664f49a18f9d0f466bdc5f5d8712ded2b6e56e86d108d62b6cc03993295bb599456e4adb889e59b4a1d97d10ef526c634f8b4f0c9a1aec36c8963241e3084b328ada841f11ac227869f003a26c435d864d0db225844b189652512483c09e8beb0da22744baa9201285a4ed42459807021e06d41ef9433041e5e540418c4d333e59945ff9b2718093136368966d2fe65752620d02f205a6c3433e4beb936200740f78beb03763ec25fbc52d0b5d2fae34f864d0d761b644b1920f17d6694420c95a697d759945f549b1803a39346b08c6e8daf37ec35e8c408af3161cd73416b8c361a7c00e816b1362114c36b86bb0c9a1b644b2813d0af22ca458f81bb2dda5d8457a8b3708ee2bce3688e988af31a7c35d864d0db2258c907857935da5bb4c748c8e945b35b4d4a8c9c8daf26c45a785c70af303fc22993b5329e5ddc2bc45c78d3e694c516416b8c361b5c5fb85c702d633bc34f86bb0c9a1b644b1920f184263a45794c218d761a7c61045c797ee171c4e8869f0d766e6c610da51083268225fbc01d169e27446b3816b0d3e5af44b08963240a226c6d692ef370d1b5e30d801d17ee1b5cca9869f0c9a1aec36c8965027a112c23594c1371603fca7c83df04821ad40bb8de326a232025fbc61b003a1b5c34f864d0d761b644b1920f17ee6e6ca1699e7021e1a7c32686bb0db2258c90789612512599460fd8e92ab630ca5fbc69f0c9a1aec36c8963241e25849029a95183d1b5e3698b4f0dae53e435a92328daf308436b942d021e1a144b194e32d791a1634f889b241e37445f186848daf2fdc64b937d0dad308635f99448c37186c91d861b0d3e00746268c21195e1aec32686d912c62cec34f9b9501fe5bcc99685bb0d76696c2a18e1c995f1a7c5a78d8101fe6e54b798caf331a655a610cc4d0c3600746108e26a65b32b4d4a8d7e98431a7c32686bb0db2258c9078359089e11c43698c211c3f5e54b54884f2e2536e6907889b2e85308634f96651841344613d844f2dba0bd423883592f2a0a1c14288ef14325bdcd45842298433084d4a8bec989b47fc30d4685acca30a230dc69f003a186c6268d110d0a1aec32686d912c2481459d8d25a65a28c4087812f2ac66aea342c01d169e36e451886851c3d3446d4e8361169e043c35d864d0db22584902956315f233be36885dd355d313600e8c4d136334444d84c4d8c3600746268cef13a2171a677c69f0c9a1aec36c89630896635434f864d0d761b644b1920f12c24814179844b08e21b5cab1810f068633bc1558cf18e1a0d7c04d4c4d969e313435c85f91acd3136dcb99788c3700746788c4d1a4a67d4238861a9a4b607c7134c4d99e231346928d10b13728649da4d2587be11c49304c4d803a3134dcc4cf1803a33c4692989b33eb2cec32686d3329e5c4433c9362b1372d3c6dc994f1c326634c4d8e1eb2af655c0918e189a4b0074c0f8d2532a71aecd974d258da63492c0fc6d3169e349607f99f5246533c600e981f189a33c42e3c69f0d76193436c8963241e226c2e3966515c1171e2e38aee99e3607c326869f0d761b644b0928912ca04f46788d118d3e1aec32686d912c6226c6928dbc99e31b44238844b285a4ed44f1848b021e06d40ee83c3078e0ffc107870d2dee020cd5987af2cda6aacdb24c4d969e33c44d8cc4d1b72654cd2989b099e31b44238844b285a4ed44f1848b024e07741de83c3078e0ffc50c870d2f2a5bdc3dc86fd2cda53d4022999f1a22428c678581fb732607cdcdc69f0d76193436c896311362feca9d8c9ab03f1a7c35d864d0db2259409e9a951bc635ac0bd981eb7336e5c6b39978b72f258c44d98089ba33194a9d8dd0b013602463758058ec646c22b1c3ef1395092635a82490ac61812b48d80529f20904346818f14365a42dcac0ff08a6601412089e3031e4cecb6e5595afba271cdae42a981fe0fec13d924b1e520bd4517809f05525652ac8d23b191a56446735b93aa5248ca1cfc42f08520e7adc8c93532f16e3e69099cf18515eee1ac83fb2f7628649b04b11962259445725b8d8c9a6b6436c5b7b917606bac33c1bb36f5289e5138abf158e01ec9af9866b1ab261c5774de38c9a6352516ccaf145a378adc5c46901fe53e4d03868d2982601c96c825cb0b7616ca3459458d3e6514620db2d1881)))) (q (q (ReplayFast.packedGroup 6 0x260caeb470b887657644d491f50f361aac43e958d08b22b44bd68b588c9b6dbc5b7461b88ba295a1b0cc35255104f63558a7e81e72114071c6d3003a158c071816b06c203cc6fb86a10c3625b448391dd1c2903ce26686d3003a6e4c0b58c6102d60d8426685630da6007407180f30d42186c4b1920f244e1fb4b3d8793113660440bb969501ba04f4b6691ec827b1934350861b12ca04f45a398671a1d03ce350861b12c6483c44d864d0d7630f459596272d2a6044b3d92271a6a03740bb87930fda49ecb668d7119f202340798887023237c22b1c563136213322b1c36102d600742b18e4510aa1c2cdaa8e148e17193435d870a90ab05ac1b08df68ac713341b0816b003a11ac72285630da217e4baa92010c9a05ac00e86d323b6310468745638d4200740b583611c8a1934db944cd82d613342b1801d12a60d84a1a8e151b9a193435d8df7086a1164389c6a110a9158e00e84cd13ce254c0b587130da217742b14713803a13344a9836102d619346618df70d425bb2385ce1508b26cfc63044cd86c2007438589e7276a5c5426642ff85fe511c5f544cda85a1b4423b8361003a133435a9251353e2fac2a6470b8e160d8400e81ef02d6391435d864d198606e45558e15099a1ad4a7c93e70f5205dc7de8cb5233e37da385c36102d60074350870b0c9a186c4b1889b36f25bb46d5470b9be6317465f87131b91158e54f8dcc86c31c2c4aa83610ac61a8400e81a112a6186c4b6890708a25b740b589f105f25eec51c470b8e162b720d0d3b513c650b40ee8ac30342286a4e5c09b06be56522b1c70b02d600744e589530c9a158c70a49f1a5c2365a4e5c36112aa1b74266470b86c21b444aa942d089a1774266835907f24cbc06a989b312a0682266c16b351d0d860b58cc302d600741b08e450d42694422e8e1486c325541b0847107f253021b0c6a1003a05ac4aa870b06c2186c4b1896d241e241c92d84cd192632a463e89f12a66272c65e8a311905133630d8963241e2584902895502d667345a484cd1a4a3834c698b328e170d847088cbf1b921a8422e870b120a24d457a43619c8a1a8430d8963241e25849028cc3352a558c0878d9724b60d846a84a39ad9e343a4aac16b18c21a8400e816b1c8a186c51c89e712c62c344b1920f247a3542266d25b1a79132e26584cd12a92c361ac8d11089e36e251cc6a1003a05ac51c8e450c3625849028b0c96936734d4a8d7a961b3854ce68cc294731a840b5801d1c8a186c4b189e718c20e9c51c49e78d4200740b589e71c892bd68f58e3a9397193482b83ef13962bda2b1cb470ac6373256ec16b1c292aae82b8dcc953f27c4720489d913a226251cc4492aba37da4f3db750c3524ae02499de924310dc22d847a8aa315642a88920913b250430c434b91320d2c44e416b908a05aa3d2d6ab18911c4e35f97748dbb278c4f381270f4a1854389842701f62b0c50c9576869724f41a546d788a603fcdca96908c371aecd1745c7886e09262cf989882d705ac34f801d0492171c368861b12a617e4da38da48b8f1a7c2e3861b8d761934a4f86d88b8f359c36e4249849205ac34f801d32ca357435d86d912c6483c53f42498b8e05ac23c869f003a1b4c22986d70d76193436c896d120e24ac427810d2d321d8ca998a9f2fe216d48e586790c365acc23c86d3109e0434b4c84532a520924368847705e6026c3da8ccf06be28e254fd94f1555092634f864d0d761b644b09205339a25b44838965027a258c90789252512114c6cf85430b0e444cb6787ed2b2235acd5f83ef1b4623742dc8a9f246a0922496c45301fe2b72495c6d702d61a7c32686bb0db2258490299cd12c6483c2e384790da66d2cda98c8d36862d2236bc5c702d611e400e86d312a6653c5ed86793559159e2cf856714c5171e36b816b003a171c32699b102d61b5c00e85c70d766cb22e3c5c70d7a652a36bc01d02d61b5c35d994a91d3113cb6e46d792a611e4369892d08ee213cb4c880515ea0bcc0978423068606d403d829507a251a436b892b11d12bd62cf869f29c61b6c4b1896d1136483c483947b0876645c23f879318de60241ef99ca925b359cca546858da211dcbb4461bb0e2207c99287e7013505ae30d816a88331064b17461b82826a82107c7af2d51069e2cf954882d705ac00e820f034e186c496864d0d0a114434f892d0d761b644b1920f0da211dc36999c91a7e50b4c0395290b0e049c517824102aa19e48354a9f836a1844211810f35a51b76ada9b911351069e107816b0c361b74326801d0da62a7c00e81a70da2112423589d1285a4ed4c03812723fe5ddcacd970529562faa36ec01d0da62d3c4e8942d021e6e4c2e38be3371d186e107816b0c36193400e86d30dba2a7e3d4879b2a5219e483c4a4588d62a7cc5146dd8d3e193435d86d912c6483c61099850db9186e0b5861a925b350c70c86bd150d083e522816b041e24b435d8a5b32c129160b5820f125a0074713492d803a1b4c49686d10bba1ea45ed86790f3641e2496c7a90c361a7c35d864d0db2258c4928c21125a1e6c5c78cca8c3700746b399a332f1083e0b5820f0d3e00745a786bb0c9a1b644b1889b32be2c32107c16b041e186a342c69f0d766e32107c69f003a2744a16810f0d0a1aec32686d912c6226c9078a45041d1a16a16810f13a2) (q (ReplayFast.packedGroup 6 0x1332342d76f276a072c23b86d1300e50b4342984d086262bcba5530f8fd20d92901d6251b6946c638a94671ce51a2e23b868b24ba1b7a506ca0d28625bda5eacd451c3a31446f382ef08861ecc22f94ce930b50b436884772e0a52ac24296f68d171a2c8d8801d130a636c42191ff125a480c5b38bd5088e1ecc2c9885717992d8636884772fe62d84b7b5203b1b6210c0714985a362007422786d3109e26128d8c0f317aa4c5c5cb501f98d24c5c60e4ddf8ee21f52345c68b14112d86b3693de8d171b4423b942d0d164ed4c03868532024cbc0f84a1f8b4a611a504c6d3195d261623b810d2d324c943b182f7236124a649a892924061b5246dc64518d92366da78dde919369dc59a471d8086059236fc6d3199d16064fc94f92f0606243488a1e899b13345d645638d4610e497d4547a97a6a7c80f4545974605ac6cb44cb8b3e6e121eec0ab02c90d562b19aa086a710ec1ee845b183a28246378c69188a0bbc3d9859326de236c46c88d711a615142a38929130a23242c086df0fa60d4c1aa871d099529862c181648ac711e43698ccf08f21b4c427984f021a158c3d78bcd0b3e29825a9cb53262e2d82533c6bb26310f7635d94e283cf11dcc149b0514ce206c0f383dd07f6516297dc6bd0b262a926bdd8711af54b262de866703aa5684d6d9390932766bc4c952b7a12231a294cc67d20fd2c6e4de8b1aa52f664caee528b88761a84979527ba5ce1722935c469077a0f1c244843129565bda181c43d08c60c0a926d1f30f5242b2186c6af087a03bc18695b5133e26a447891f52b8548d6231956a9ac358440cc8d60a46751341a2430d8f4203bc18695b4a3e71134c6651dd8152087cb1651cbb07a0c1a8e1c43f05de48f413a879d2a85440e9e286fd24d5440620e98a6904b110441250e3838255fcb924421884223f2548c45d25c223f447f920504a62a4412850c788ba4286357965a9d2b1f24821430385de1e7474a8369060652fa750c11d00c2214274ad5cd06da61ac18342c39d423a5486382c321413b1e76c8ec6a18b109ca1450b9802200340fa4ea1a1720af41648ea0a173440c15d8ee8a13f42e484f82c70572440284fd0c50582427a85cd18321720af48714ed99db26ba455e4ed989f6141c2848ec89daf41e474182071edd3b3676c971709ea3b32763cec71dad202e02884c08e931d243ed880b2ca53e26007967e9eb302b405080289be737cc72a40219f1200847ac82011cc1467e07e96fca32f00340d4497db6a21a62405c97d101543761158227016e19da0ebc1d7039a1c3251ac07b045d096e509868f0d1a097412d842b0256286c51a8174a0af5d6c9764fd9844e02d4c3d4f9d93ce4afa761c42734d93a661af818d2aed392e9c1946702b538ee05b867304612afe1fc835933221decb37875d157d386605a92289c23110caf24e0588861e7c077955b251656e26fdd2fb34e537ce3278e369be3163cd2b4499a97a12626f1c77f2085374636186c51c9532066408ddc9b93166cca84db9816e5dfa6d6c543171d36ae38b82289af750b423b9699021a5c14c024c1185e63044ab64d7188760f841b899bc98830ff46204d6d8cce08a2677c2f319dd287e07f8a1b143e0744beb4c1188a65e0c07f824118220624d9e4d67832a090a6b0ca23044d355607b870d327602741174d3faab64adcc744d3590024b1a692c40923bd33e621083e711fa4c3a677da4d140211cc09781cb03a26df43868c1098430a8cc639b5d08063082667c84f189932bec279748993b1174ac64c97a98a582a643c3e72b1d320e04e80289903648468d4c4d8da211dcc604c41ad3e0d64918819708a25d9c9c44c21825a04a4d328028983f048caad4c11816a056a5ffc18b033600a25f2c4470fe662c4931983a866f493c19b42698cce506a133c26704d223c25f1c79b31d21aacc7e4bbbaa3215acccd884d0ec652f4a7e881e974b1aac8b44b9bb53e5bda5c7c6c12c1d2e0621d891f11f657625b7c6c10a861614c704b6b89923f625adc6cf36752d665ac83e725912d665c083ed17491806358860096ab63dccc44b0d87ce2ed254fc27b2496321cd1a8f28924323bc9c348cd86360b92456c42905f25cd2396ca9f09b50ea622896c7031e2b0c12340ed961a1e84177843b08b6229c90288ad119a483c42d88fd07526234c4795b706a6248408f811b01da1cb442e83e7117209e25a4d349310664d472f46d784be1b5a586c45b07c20d448f9892095eb1ab43cf80ef2ca25414ad84add91de21021d1c35907452b66c849034893b0f8424e4ad18d5a6662566d02f206214048144abda32e470c2818ed895574afc1d2996a953f02444f34a399ec2174c8174a31b32e243c76149f196b62eec0c18ba693cf1d949598346936314fc3af853692bf257c5e0464da86a493224bcbe1179a1934a9f87a9092d19363268999908e2f024aad4f5085e6c82326d7010c9a2f32443c167133119365e0864d110e255421d95d91356241ca998ba292ab54645bd488788ba670a42ac9070bd919363268bcc8e17114c04d464d887657644d489ab23ea241ca99861b0c9a21543858b6b159a5eb455e8b5490ab2b644c18b968e172b64179843b2bb226ac483954d09061ebcc7899f712bd193621d95d91356241ca99864d10aa221c3859b6f1735221edb78b8890ab) (ReplayFast.packedGroup 6 0x1a845888d59268647aa5aac45d088e1afc36c961f061e258c030889b340208e40658850962329fc2db4a098d42282436c4b038d7e1b6447bc8f712d929fe53f813316ad29fe53f8a9d18d12a5605d822e94ff03ccaed8a9d218e387246dc8db18dd291635f8c30944328846ae47f1ad4e646c60c45ab8b560cfc3f845ab948a16ac35f9a6e948b0cfc2dbc5b71a89289eb128e48944319146ad47f18b6e2cea3eec13318fd16deaed80f28b63065c228835907fa61ea2d5c33f0b4f04cc07995db19650cfe099833f15f22c54d258b46867f16ac23c8133067d0e7e3f6975883d307a48708c7c867f330c6598c7f13062be2153c595022e6562130c1c12cf1074e026957c82672744a1686d30fe25dec079813305125c3c3688473326e04c45ff81d303aa079c1308a27102e02bc02380452a065f845229015347616c438a884f1daa342a0e9c1332e1e03cc0988bff0da61fc4bbd82890da211ccc9b82a703a602bcb918a13138e29fc9fb9287103e0e7cbdb42a78fe204ccb8780f302622ffc369977b0da211ccc9b82a72e46536c1d08f290fc216da153d76f01e50a2610d93b4826750b4079813308121b4c3f8977b278e0f7c23986a1109e5aa419f838d302e340c5108cde826703cc144942d026204cc3ee42898da21fc423980f30da650b4bd3828908a2479c7959223252e3a44bbd428981e65dbc36987f12ef61b4423980f32f4e0a242d38a7d2f721f8440f966d054d169e96482612f724a1cd1d96d685131b4c3f8977b01e650b4099813117fe1b4423997a705120e8479487e10b4e16debdb881e8b4f50b45dc86d32ef61b4423997a70cda199c40b8629273e4a1c165873f0b6e169a144c6d30fe25dec368847305125c8cbfe828912a61aec079942d17721b4423997a70c8639cc35086d9152a258a144c0f3285a2ee436987f12ef611cc1308813102e0a24569c9e12465169e2d396191a152a5644d8cdf181658d45844261a8fa098253fd79d142600a4051964c948b066c1168a2721320e82513c66d016208b2487cb1116651fc6239925d01e505ae69d8b312c4a37fa079c84502d60d9c2bb923b01e517ee1f38b5481e705ac1b385770bf603cc1798475003a2f1c53387f101fe6d3492587070f6a5cfa3f8c7f101e62c0c48786db12c24814aa58b7a8fe300740798bde8caf40e47db861320b517ee0798ad32e110fe65e595b5172504860908a94834b30ec3f88de082d72c0c07988450d422ddc35d955d12c625b4907890716d206940b584a114fe2e320d2c0f3108a1a845818b772aba258c9078961240a2da4b6c8b7307f22e24228835912821aec00e83670aee1b4c7498a4505f2069455f8a270cf25d9c40285fb145e56b40da94df00fa59a429d865717852e2607988450d422c0c5bb955d12c6483c44d9b6b2a852dce5d895b517112da65b995b516d12dde079801d16ee2f2c5c986bf27bd557635d9b62aa975b645da55498c0e5f843b5863c944f0d642248a26867b0d0419e97e302c51ede3db88171e692b2e57c81b915952d7e3cd95b09463027c1528080921f1a8c34f8b5e90a762a44b147b1b32e28c448788530f61550e5c6923d16bd538e95e93fea42b13cc8d950b3a2aa42cc75b4c839d6e647c8aa4b8b86c6278232bd9970c96195a11bc4430d4608da053c2a5014e0202136c7750eee09b2581cb030da62e2cc27903a97172c0c1b38b8b0aed2c0e1b38577285a04bc36985b51086038c5e3902c95ff0a04c438f288b4f1b4c2d38b0315fd2ee61a097b52e6d2e2e224987e854f0a9c90a4b7585e6113cb334b7180fa2832544ca2f048115de422857723fe03cc01383550d422dec5da81c1178e15d2504c963241e496c63f4577804e4e041aa80f336e228245448b7b08b61aec2bb86450d4210eca99971b334a23fcb728251113668044438b5e95132824db8952915126a042bb8645179d2a2622d86bb0d422dd421d9a2c94132dc45448bb881db03b4b6c416b9716611c2cf8bb6804f282464194e3273a009c0b58bde804f009ca3d54e386aa4e046418cd11aba572c72654bfa8fa065caee80f501f62b0cc9d809d044d527e35f86d9265f6e044b14c8394124e7400e486390c6496a4bac0a9190521269d3822e8ca70bbc4ba925a8367212421c86bf08b66d0432988ff0366481444d932f23c551ee0718bcaa6974a449a549339c821944717486b888e1afcb2e830f0db224cc44345a18b4221aaa34c19f0cce5f1a945c4630d7e4a2aa23c16502c201b4061542982c2552c0b24bf58d461a745fa4b7781c62ddaa0dd6db23c54f7e2cf96f0977b038c5de5391956a38729c4d1eb1995047608e8850a70315146b5537d908a56ea53bca83016e05dc53b822ea6a30d6422881972bba288c7ec534988761a843229380a68710e444bc45d112d24a6350925b0b4a55222a2c545273a24a2997c88704a54cb63368a8292530d5464686bf1b0a10ecd048d96910f018444382368b5716accfd47dd97fe08c22bbc6a10aed133649489a886ab0d5426687dd265a35aa0d3c1a72cc94cb674f8d84a633038c5d147dd899a1512345cc2d2c6a348a266c3550da61a2cd5084770da21334795976f285a4ed4c038a0d024e072c50980a91b7a4c6422587dd0e1a05942458b610b5e087429d84b980a612e298ccdd5262e34c2266c68b108a))) (q (ReplayFast.packedGroup 6 0x31b41cdc9d106aa639c34e8f2b0736168460d8c65150e31723eec7f3305d19de1f08c448b6f1aec599857f166916c60768c388b4f0d54720976f0b4e28846d18e0105de117c18645a79c9226f46ad45a187364ed40da942d021e3184634857f8c8a161c2a186d512c24a244a0857f2f5659a22bccae10b2a30ca221d4bd2d1d0e7e3229a3886a70d4c616439b8d76500219ec19f1c750c3e85c99db254a042a153c19b016208c20d9c54d2ed904ce2229a7a824b26f470b40ed81da06cc09980ed06ce049401383550a8a1a841538bfb073e0c3c659845b2cb50c3e079819f0d76101c71d8a1f19710a9e1b3833d02670a9c3508132854f03b40d9d69f01e504ce1b381250266151423180f303ee0a9c22281b3061e31420d9db41348223f413381b318d10c3ece78e14854f0d9c09285451aa215e46ac413386ce04942a2846301e603b40cf80270c120d5422484070266190c35082a714fe08ac05a809d06b6671cc3d42a781da0d9c0798125004e1514b6086a108c607dc187839b15de0a9c634439b88c6172c35d8443034a48f2187c6a1162a16846a841338d420d9c0798407089203b4092854508c6067c18781b502663f64215848a82670d9c09280270d761b644b1920f0a8a118cce880f3089203b4b6085cb03ee04ccaaa87ed33c22b7c4d9886a8267118c18781c133a2169c4da886a81db0d9c09280270d7618241aa854501da662c35086d912da241c09992e1196504ce9ce80f281db04cc1b38125004e18242a280f3073616c435085b711b62884322984316d22acc72080ed1c0116de2d8839b06ce04942a284630266009c35d80f30db20c3c4b1896d0382483c48385b718da4d2462845b796d22364da08d3a8b630e6c1b38125004e18242a286a10b62659c69c98428b630d9c0928545004e0e6c35d86d933a225b459d89070b576d0458a439b82660d9c09280270c1203cc20385ab0736190c46d864b0c8a065c5418e32873716ac1b380f30d4204942a284630266009c30486d3061e06d40e0839b032e52b462245ab86ce1a8409280270a8a16ac3048a2132ce191474d8e408b570d9c0798407024a15142318133004e1824369965d33a20c3c0918aef036a07040cb8e4314fe19dc05d85b11659169e231830f33a20704571413386ce0494013860906aa04cccc586bb141104ce09986a306ce049401386bb0c12151407981f708c6169c2d586430c9619145598e330366610c2038a768b57169c1b381250a8a118c09986a3004e182407986d32cba5a9c187812312c625b40da889b120e66d4da08177073638722d3c367024a151423186a3004e1824510965d0246169c9458e1c8b4f08cc1b38125004e182451087f112c6226c2a284630d460c3c0da813301e61b4cd24839b880e4372099c367024a009c35d860906aa04cccc585a7073504ce3518367024a009c304854501e6118c099835907fa16ac2db99672d4e0c3c4b1896d036a226c48399b5368205dc59d84492e4116de9df97788b571a8c3048a2133a22c521cdc367067b04941aa8c7e82671a8c2318133067a2914598433d8d46182436981c1061e2914a2e413388c6182451099d1061e07045874125824a03cc19e81332d3e2fec09281330736673c66145a7ac4e2be21cfc6bb18622be21cdc1250fb908b605a964c834b267c4d4920523ea16da092c6a1067a03cc09283fd033e169cb4f822d08ba0694c2488ff241e2c0c321839b2eb1069660e86a10876117435f836701e6067c2e581f7034a1b6432197590fda209c1cf85ab133d0696350843b08ba1afc4b08963240a226c8f1888704a504962d3845d13ba169c1b380f3067a5a7c21d845d034a08b435f85cb03ee1a84b8d812523c6094c321839f183a221e51f8886824b1afc49f8961240a04922d3c0f32bb61afc35085a710ab296c36d41a586ce03cc19e969f03ee51a442a81a48b5716acc9f439f81e6067c44d88a311fe26accc4911307be0e7a42ac43b08ba1a84b8d91e310aa1afc22e85cb341247ac2f688fd11fe226c2d58c5a90ab21544b641a581e60cf4b4f95db0b963514222925b133e26a48fa893506ce03ccaed86a10d7e1b6c90281f7247e06942dbc5ab04a1069623081a48b5748141298267110d08b6079833d0b565a7caed8141033e102405a8b730b6e11744ee845d0d425c6c8f181b5045a190c5aa8c1c96e710241ac82a3318e606cc94802902525b522dbc6a10d7e351499786d90c8608b40da925b133e481412884611bcd169e99785b6867b0cf423c90ca867b0cf42d34a7f8462089c3219986867b1b4cd41833d0c8629fc07985ab2bb628f4c21433d96e60cfc5b98479067a1afc53f80f30da61a8442786d912c248146208125824a34ea5b9c0f30da616dcaed884f0f526e0c3cf908c867f1a84581433d96e6117423c86cd01e629cca3e84750d7e29fc36986a1109e1b64b0f830f325a20f44b1810f036a1ed4907924f2f9e1fb45bb833f2bba28f4a5f8ac3044a19b431480810b5e0cf25bbc409050655c25b9c0f314fe1b4c2d595db147a213c52d866d33c52da61fe9350911335043228d4290f747ac6ac4125adb23572075cc85198503864e786a308ba1afcc2487ef143a23f447f92051136478c12999dd00c2059c07580e1030e049443d8888962309246304a7f94fe1f7453f8c1d14fe) (q (ReplayFast.packedGroup 6 0x4945ab415d87c60e02075c84f202101860af86a301d60184087812501da32ac0d18a5b32b21b6ccc1846112c2258c944889b02d61e940ae8d3d1a66150cd69964311ba18446a1415d81d6057c0ae81a381d6129a0c3c22f044e19cc0d8415f98a203ae0af806101d6117421c86bf021e482a075c15f0ca6049407580ef198505e60e68e9882bf17dc35f8061021e1174129920511fa128460e4061824a01840af986d1956061c35186db12c6226c487961b02f2285469e418782122b946098bed1892311c07497ae83030de49f9417981da169a0afc06102be05e44e787ef169505e609286531996589457c415f81da17dc35f815f15be303cb708c1682bf31a421b845d0d7e12842c988fd253a4814bd194b881d71a2c5fd886b3331038664993f31929018607580e10d7e01840ae8d3d35b25af20aec6bf14c63852075c06118a10386253806180c203ac070815d1a46158c6ac415d81d6018407086a30942682c47f85831136666406e815d151503860708c0d3502305a070cc2d2b9631a2030c0eb046e172c0fb81870d46038403084390d461afc07686d302f225844b1896d240a226c48391e323ca6664b2b81b502ee0dd406e83df148616bc545815e82f35af48f58d4880c31afc0768d290b3e5af4cad896112c625b4902889b120e01848f140e18d460cac22e86bf028207dc3f780e1190a128450e88fd11fe06040bc92051136478c1299999151a068a0c3c6bf01da215460a8c0f030e5af242ac6bf0942241449a96bd18c103ae2fb8653024a03aa0afd00902be02d4a33468b8d461a7c5f84187886a225a030c06101da4d1451991e5333200d40b3818701962232329c12518fd159e23181230b1a6562253c125196508e69c08ab51b6908de11c8125046e32b46258d4132e2383a11bdacb01da314411b889f1136249c4b184a70d7e2152253cc7b195203bc2b34237846e1a2a130c3e104c108e632988870d4610e44448239094e354c2c99898894f1a8cc58889b12c621ea11cc653110e10e435184a111fe682c44d8583094e08e2444c0ed0fde3752443cc1d0ca623dc4438c630d4247aa443c8f70d3a47ac634486b9136258c9bf8cc28ca704943298bf50bee6b3c9c446bd8d7a28923d2c2371a821a2ec588d26846f594411b8e0f030636ca329c0ed193517de0928bfa8b6f419c65c45b181ba35322d5c5f7036116561868efe86a74d3cb7b4125824a6a82186d2db2ce905ae3d28e0c824b049418689d102d635746d293171c990c3609282592ede0c341a98c451a7637dc266c0ef0ca50d4e18689d12ede35e2186c9d1024a09640b5942d024e4ed450986bb00560d54087976f0b2a0d4c2d88a8b203e0c346a88d591a8e1eccc74864b09990c3622f82ef061a4c5c71f435386a22f5422f86bb06a61a8c8ed99ba8b2b049412c816b13a250b409393b5142600ac1aa810f2ede16ac2ca85b1a76a50b40938a13015211dc36898070e2e05ac5b889d12ede19cc71d9ab708162d822d5cd231b0a11641f083532d76365a2cac6bb1a46363432589288aff150cb09457985de0c320e8cc612b6a30720b5d6310256049c38b81d50cce63642de94b2824b3cac0e889530d761a842bf81251b4639042d589a9126a05ac36a99af168905ae51095f132cd04962bc816b1e560744369857f276a06d4bb780ed1c821654092844d2bd616d4bf898cd2012356c13a8d18824b16ac4cf88e50da65dec402895b024916aeada8d5a824b2cdc2d581248b2b16c4597457983a215fc076857883a305ac9da81cb285a286c0ca84770da2601c5619a0703a21b7a092c1251a8115fe0b5976f1e561a2c4c285b712a64ed40da942d021e11dc36880ed2ee615fc2269a07086253441e696288aff16542bf45b78d161b4c0b593b5039611dc3689807285a286c5618195340e333a2cac6450d760d5434e85b70b2a232421d8d7325e5165632286bb0b2916de32286bb0b6e363c9038d1e8b6f191435d83550b2b1654d1c457f8c8a1aec1aa869d0b6e21ac443857f324a2cb2443d925165521ae5858b1b16311a2e369816b276a06d479580ed13a229f44a981950c8a1eb4345844d2bd61ea42da97f1319a4024663821d1f4e4714bcc91c88d171b4cbbd88052cd221944b2991a8b6337e4b748d368b572224b748e168af32c946958dcf2dd2371a1cdc59f347107462fc9a4d025e1a3434a81d103962b0c2ad8d67005105ae0b5839b169a15e45138d5a8af331b40b5c39b0b6215e40b596bf1c3a2cecb128d4482d715e41cd869d087205ac1aa98b1113623fc4b185ab12d642446cf45ab8b562c720b5c5790b6207541cd942d0d3a1a2c43598b11136258c8488d593162226c47f93210d3a5cc41ef97cd02d521ae08780ed35a263143f8c0ed1a611a2e0ea85a13162226c47f932109060f7cbe68b308af316c4b5f8c510af20d541cd8aef0d3a4adc21a896312da226c483868a8af30e6c34e85b1285a075457785790fe2120c4828935256d1fc61ef97cd0ced15e60768c0f186615e421b86bd21224a744b68459120e30bc24183df2f9916c63f8839b01da254c35d86453236258c44d85b13162589c698468b92d61a2a2d8c39b12a6646c4b1920f2b4a16c23f8c39b169e646c4b1889b01da2bbcc588b268b4f480c69345a181da2c9a1cdc39b0b423cac4e885a68b43) (ReplayFast.packedGroup 6 0x169436d46a182b60c8c05a80a905211a2e9858ccc8b270a5c2c9459f8ce636aa2c9c35107c6221a265d7e302b508e611c800508961b4c265941d01fe5ab4120898d02b605940c485af08d6530494a82232ada4cec03c9a8529ea53ccc4883228ac3020cac244cb8ac2132c630859f185a110442b87b318d1158611c939d1871132e265868b0d7e001411c844b2bd6507c60895db05e61a8463485932bee31843cd98e9133e269c4d48927126a58ec35e80dd0c861584b948c6c8d17001460888c88997001411c8c112bb630e211cc00509961604a7c96ad18221a6c34587dd0d7e08e48518e148fbb323c6548cab21451a2e265800501fe53e434d92a718225ab446888d90da61a2c2cf995b021e2232345c45d11b61a2c3ee8e3891b736444a28d8e91b31afc9c0868b32963712468c4cb000a30442c08cc336a63232265cc510996234435084351621234635084cb086a23443698ccf17ce4bec5f948d1800a23266778bfa912f483c09e44cb912e132ccfd4897800a03845fd48919272332a446c15b347e0582444c13d1356241c49c9321187d221e23090e290f70adc8d8486b803a2ef2431c6a51b91215622d833290a71b046f8484b88922afa424c4531395209e4238b808fe31a9c7f647ef8b0224b2134c01704d11e960968a308e270074a3d45639096158a36cd9552ed51a7e3218ed8866f1c0419b469db3da6a6a345c84b3501194e5e384968ca32f14bec45f781fa2dd22d3db39092d168635f8dd08b331a8424b4577a70235a20afc30102bd156e1b38576804f0d9c013454582e64c3a253c3670a89038e0fb80e2887b10e4532439b8d6a27221c2d2e3035d09a600f855a81db08548f440e199de0d52002c2690d7e03840af80052d8203b41c29b2d2146303a1c2c15f1aa109a6329815f82be1afc8ed9846846f055cbf14125a51a09a2070c0e11ab608dc09286bf01c20e1434e8d512b4a167c3cd899f134e249c2b08d58870b0e6c6a8423781c21fc2092c12518fe038621e82370d7e69bc1c287f301da03843d686d30f3a1ea4bf88ebe870b03b40708b26846f049400280e1046e03b42268c9b15f20e14af5996f19190e163d6844d319a1ea41c24237894e1afcd378236894f038409280ed15f2129cc738bfa894f5b445f4423781c21684577869d3162226c4b18236867f22ec0d8415d909208c2070c0e101da001419f840b02ba1eb42cc8dd91c82129c68c4599800a102c076800523e61ea405b85a70f3a16622d3c7a901da32d46e68cf50b3e218c75782c921590cfe00280e104a71134af7415d800a03840ae80ed12661e7c3d687a90b4e3764129840b067e3462129c15d01da001407089330f3e1eb43d485a704a638d42268643266a11ac4d791f30efe6c2c84f8d188b4f19446e185998fe64222129c64b1c65038621e85a70b32094c0ae800501da1a7432885c731ce1afc92d899f240a17dc200840b01c117de05b8db9265a06d40e781db0362311402484612c12056a2e3d8e718b1169e0928ccd0bee094c09285a68b33094c0ae88db31ce10f654e8e4884a703b454e8dd482bb03b400287ad08d604940ae89af0f5247cc2cc83850d7e1e749be8d0f1c8209d41294385b47a33343ce82538fe643220aec00502ba04941c2840b016a1664235848b084e578c22286a10b8e1a2c6368e0104a6118421e468b8d7e5694d1c89a923ea62c426545c797f633342d3d51d19851666350812501da16621c2c0ed024a169c350949f088a1a845fd9a3d24b633343ce8183134a1fcc47083852395169e3508599a93e326a253c79f067d10f60bb8a7e84a71afc42986d881c310f44018c4518160384934882682d732d4846415d84a605ac0ae433f84ea4932129c15d024a4df435d8cd082d71afc9be415d82ba03b46e68e410d7e476cd1c415d824a03b46498cbd02d632fa002c0051a8a00140928cb302ba1afc5438e1c82bb001470a40e1887a09d40ae400581c200146a8843b1509092622d8a5681c3194c002c0050b4e0cfa002c005067e04943d2406183b648a2002c33f00c2001435f845d2b6a129cb78899f0b064814129810f02c6058404e9508800b01840a0833f0492182409281f701da0384ada89a9135624d448393f314d24c8434585c70f5a31d405a8cc532f616647e08e8701322244002468b83b6328a2e3c1990cce16f48f393e1045608a421380f5013a47722ccc59934f90386ada89a9126a038219fc24900c20494661845d067e4e3c3f689f2867f03b436987ad1b9a39043f9884f2125092619f82490b4f1a7c2e344a788ba56d434589a90c8624d449d4249824a0cfc030824903324f8406e85a6867f3914124843700c2049407686bb067e6d5c6618dcd04c237dc2538b472f62365a253c179033210dc9f08a23158602746b0822907be190c389433f824a330c22e833f13262d1a19fc061049206649f080fb23ce03b40928cc30d7610dc36987a9109e423465a8261371205e45118ac3367a02741558229218a0204339938c8493129c21b833f0d3e092219fc4a71c8a0cfc3228e40894f049466880ed024a662cceb86bb0db2258c90784a68f4b234457c468bab6a1e844cf9649240a0f7ca0d45a7ab6a1e844d389272c76332a253d5b5222666ac64943819baa56947244237a3d62d2a0d1c88d030905ae4f4991a82bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9ca6287ad0c9600146d381151e9515560028da68aa71a9c3f985530aaa178490d46b58d4654446c286a32a2232cc35195110d6a045435d92a72c221ea49a98f490d7b1e743cd8d3c8d771ad408a83672e221eb47a546438d4e16ec95480dd1c2a168c3cd86428d6b1a8ca888b3a8d47603c325468b88b65c64bbc4653800a394a325c00516a119160028e288c87294470e4611800a603c59c45b1a98e556a2d3c7ad22b116960028e1a8b3301ec98d4587884a09722bada970c75159e308857a8ac70ffcadf81c88ab70bcc5a44005908a0014d5044cdb3de6cca25cc76107b110fe35a8ca4829b045c0a68e6f049d10f68f88d4c87f301bc0f6439fadb237fa1aac413018d069e9c194eb0485060660f92b92469047e9838d0a81c727c40718db681e71bf49ff40e382f605fc62540e1960e4b04029c07902b5009e2a18b8f1246543a00ed2450b9100160718005179a001407980e3175a6c7400280e316f6274400e80270da217740704027800a038c029801d004e069a00ec005023e2744071800500a60d5400280e300a6007421a859914ce194c552818086ab2edc43586bb214506068518b9c81c3001408f89d1000a038c329801d14ce169c029942d276a04ac5ed86d512c6483c0c080e107f1060666389f9371605a41e381812ded069e4e88005003a038c53384690da650b49da810f024e04ac0d3835501c22e845b1871317a238145c9435588d2112cbca8239a866122a0d3c6b70da215340d99251248a12642e440e181c6194c00e8a67034e03843228b9f179e4c5c5c841a781c60e7c5e44181958627e42299ab328926aa2070da3925d62e42013c00501c62f3400280e3003a2d9c21f8181276a50b409584690ab60384225848b286610c4176802731d22ed46b29831133d009ea16812b024e1b449da8469093207740138a1881c3038c5a984cd01c1009e002801d01c6299c2ad844b0e1a122c0e49433078e2d9cbca94630f721bf4a2487fd29ea6aa4a3786030c86009a0c0c0052631047e0718b7a81c3038c5cb40538ab60d545b640278d46069a002c0e10d7e08e400280270d46014c22591db023e1b6a029c0e10d7e08e400280270d46476c36d896328fe03848ed843d0b1a1afc11c8053016e12e435186bf23b61b6c4b1920f030204f46e6443d81c21afc0138005247610f425cce15214636f221ec239341603820c0c43d07c237fc0c08df681c300140138cef05e6014c11c86a30972112ccf4941f2bb629241ef85751996329c0708cc30a8657dc2b3879b2a7a269c666867329f65ca225cc005004e33bc8fb8239196610e4d048cc2894f03745304123b25a1ed4715402789721afc11c86a3000a1b4c25399e90ac6118c8ed99590db6043c091896112c622346ff920511360374b6c8d4d004e37522b1c005094e67a425c82390d461b4c9c08d9f1af2365c230858727e665644b1810f113616c444644a7847212e435185630c96129a2b1c2390b4a4e046de85631ba9169611c84b90d461694325d391097208e48ed95828b4b08e425c8053016e1a8c6cf8d8508ba47ac4b08963240a226c21e91e3316247941ef81b50b4a368a25cc0050dbe12e49ce80e08973001402986df047210fc25c91db191a332c5508cc28b4b05dc52144b9889611ac245929533d202dca1693b51e56049c5b08a1316e2087429d80fd097115d6da58b9886f30754114415f881e08c208dca1324f9014e11c800500a6046c67791f7088e68247174121905a18ea08dc05304721a8c08d8d8d156a38c208dc053000a046ccf4846b252a363465c8def1a165d54916411b80a608e46c68e0b0ac638c2029c2390d4600140298cef23ee046c22587dd023f261c4b1411b8472047c0af8141023604842d29a0a824316343518e1d14f6379c2d291eb0aea0484cac411b8472047c002805319de47dc3698c21109e4bc4396811b0b4a682c91d8dbc82371dfc369884f0d46169436d83791c3a340c713877102351636230845d1bcd047e002805319de47dc23a82f304721a8c665858d023e67a4c7f95db1492326c3458567135224d435e86430c96334436687b70b7a5cfc4169ac68acf5994661411f800a014c6778ccb0b1a47dc11c86a30db6258c4438053000a33bc8fb82390d46332c2c686db12da241c65986d32b824c846668ca718422324b21884f0efe419c264872d2381046e26491c080a700142b3846b24ba4a543bf8053141e33d2029c2390d46057c0a0843f00a61afc46884630b4a46ec36d811f023625844b1920504ce214412848d18d7e428c6cb4053847210fc002856708d64a543bf844b091667a435188d90b4a2344325805291a3159c00299e908d64a54225848b0b4a236411c843f0efe1a8c46d805380a6329c8338c7711a23342029c46b252a1dfc225848b1e56014c72687930f66484a46dc567000a11ac94a844b09161dfc46c85a504721a8c35d86d512c6259c90789892cf61e4c0298c771bbe1ecc6654053a85a4ed4787812b024e072c509821d04321c343d88053064523663bf8c8d19ce4ed47958f0f36c2367c10e8da50992192c8d948d1852e57d486a45678dbe08e435188d10ace3612468c2390dbe1694ac146df8da61b7c6678cb28dbf08e436f8c8d0ac6332a2b3c5671c3903860708c9a91935dbc66896431999221ea3f8c9a8fbb) (q (ReplayFast.packedGroup 6 0x1accafc870503b255942d9811112a6076400c80172f3e135c05296030276190a389c189039e08a236fc00502a25b04b7346bf800a1eb4a6286be8db707641108073048a1a3c4ed46d5a412192a35fc00534361dfc842429fa04e404c7d89031159a0a7c81b4685800a36ec6f2844106a220aa321d40b0101175ea68870a82a305441798caf0222254c36386b30cd61c14afc84530222254c0ec801908ea0f84cfc40a783b2006400b979f09ae580c40d80a7081d15fe6c48d630fe235ba0a8c453195e1acc08889530e0a076400c80172f0657e40fb868502a20f842d9813b09ae0294b019aff081e0b5416699ef1cba3cf47a188751e8d0f8640d979f0b650546657811112a61b1c359866b0de6114c122817710861c1400c80172bf25e0c8f385b32f3e580c40d83df07c22c5c0a8888516990f8658f8b370fe22ca21a6c005192d0c260028e0682230444afe86a282231a8ca88811082a34aa406e8b210f361afa088c34d0612044435186b302a21b243d48cb51b7a2c9c2d993730dea19c44218d2d0f5a0f843218a7d032a26b406e826087c311741f090532112175cac643e188ba295c6e34309869a1a8c33a81112bc21ea465a884307c20c242bf961101ba620499e86bf0c86117479d811714ae371235fcb2316422e9409e430982221a8c1a686752bc2210c1f0815114fa06544d680dd061115fe35195e110860444593857f0c8731e464a96e9192515feaf088430db634c21f0cb1f1b6636d4b748d26869b1a8c08892a901ba36f4184cb2704c337346ea8543104d08ce70e8d451c2a5c442bf41118222210c0a441a38dc21a620a4c6a30d661b24af086f50cea16ca088c6a32a220442089c8fd2f4a38fa088c1110d461acc0898671254e479cb089373086603740a481a3046609846538c7f07c21afc66142618d86117413097c31bfd08ce5988b1507c211643ce958f0d562d1a0d1c1130d461acc33893730b06584406e91e708664a9c0cc86c9022205443048d450f3a068c30184a90aca38520d1c7ed2606269c4c487d30f5e4b2c04341498d4658449538671033205443049a5912b229f42d993a1141a0134d5b86031456581a089c6a30d9204443598151022605240d18e01169a33341f094251ab61afc72041a38fe656944d58907034608cca1293211a7637dcb748dfe84674c8465341a396622be422c94250265052622086c30292098470041498d8611042dd86a72b4a267c4d588f5120e150434c85450e1612841308d3a82672cc458a83e12d85044e08881511676388cad2899f022632cca128d451c2a5ba470e4113a40a379cdaf972482231a8caa286b302a208cc0fb8309022604cc2e581990ce24a9c8f396112bc2109c21486df034e1ea422096f518fe337c1f6811082671a8c18481130f5a190caa286b30daa1b6c66687f30266069cd1e90b08267551466686a70d92054423686b30c120a8c20181490d32068c213842907aa606c961834d0f5e20b4ca081328db71e74361845d28c2563408b86a71c911b5663f8d5b08ba1fcccd346438d92054423695450d66182422982f30e0a4aa497380190b921a6497f988282271a8c35981510226066433892a723ce5844af08d45084e10a43ce86df034e340c1e9c7a936b5044e351954519661b0c18486c90d66054430487ad1c465c4408985bb0d4e56946a2899f11ea150434c8149034e69d46814149b18e0a8c20181490b91068e35994e1048a034c0ca810682274aa432180dd1c1e2f8c70b41118d86117490696572cf240047b08113022223f40de82670076068a184c6a32a8a2be435186d50d92054423686b30612578437a883f0ce2160c3d78b15169a1a9c09943098d461b5459d845d0d86054458a879d0db6109c21483d3033219c4b0880dd0dbe2c2450b967706111b7e36486b30de211b4151840307aa477c118882d23a60d321e9c45d35122d344cf8885240a0fb41e98b088db71e7436186c902a211b4359860929c2479c12280dd169a06242dd87f30d4e23ccc1f854105da49ec34c43d388da0a8c20183d307aa06d4416925704a91b5635186c902a211b4359860908a60bcc38292a9254e0914973801905561724a6b92ff24cd1b4e0028d1a87675c94c6483b28d7f1e840748f9b2b691aee0028d5e86d70014669415182a21a8cafe8d6b0d4618241b586bb0d4657f40a8981919351aee35195fd02a22c9a35ac6c32f611a2e0028ddc8bc31e743cd8d4a8ac34c4c12e843f884a5cca0a8c60902a20dac351436d8ce208c4301840f0f020b921b5d3b5039611dca1686b30d965dccb8e961101ae1a64ae996290b910da642195b282a3054435a8331991a2244661415186d21ad422e86c306621acc220836b033219c4b0893732bc203742c18843090223f44819205110609442b0815086d70da435a86c3108e117422097b109022a9c6d1436995f20cc435983690ce24a9c9b995e10b06210c58e8b4b32da3bec58a43698d6a0cc4359844106d219d49b995e10b06210c58e8b4b15422d1a1b4c45d169a2c745a188470b76191c44285df060605dcd538b148663001466980050d6a322c23c844106ce17840cc864b0276369c7279b250d165de41ef98d7114e22ac2388883087e357c177991106620db41b4836b102a3c94ca18f26887f0014229843f1c8e0374c1245e1800a) (ReplayFast.packedGroup 6 0x4bd49608b07329a08a2013c6ad004d0476002811d03a231c42b290c719a5074608e830108aa074c0e88261218e1abc423879d247a330c4d491f5134e233c21b80ef2f0a08ec1ba8f9a84c3431c64d41d3aa8a54649da89850396074a0e8c4371872211c3ce8261185a54645fd845d03a219dcac786ab18c1074661c8261185a54645fd845d0f3a10dc180884718c2074435589a72b1e26241f68c0b016a593c634876f0b121f5a130c79d108e116c1778d7106e2311447f95452c8a0c0c5fd41d3a85a11dc1a941a580f250c208ec005034a04746378e5503a63344a8c8da51c9a24e472241d3800a395435786c9108e639c72886710d62561c2c18e4d1c8a1b142ef411d800a069421a814103a631c46af8ac1309e159466986c3093a2a447038da718421afc727811d2cb1074e0d285db03a65464aa286af08ee4ed4a1681cb04c211544c2835388860d4a130d3b5039650b450d80a9024e043c0da95190d9611dc951954512ee3134d6a870d02ca160c2d686ed066209846cf8da31b2e15b46c64261908e10d41309a6504fa0f7c19187932b1d0cc623b86cb2a8a0db2130c261324a22141f68cfc84c3380468c84212641074e0d285db108e1b2413083310b5a074c6ac87a91aa2351c3cd84c92f2e418406e80e083a70cc42d685830d92211c35781d31996330c65c86c12cca1e6c2a184c90736267c4d38f1f11e619c43589289124e12a42dc857b2b624ff42fe810f01ba0c8c3a086a083a71b24423845d03a619c4a8b9abd0d865b94128810f0fb90cc636488472b0e0cc4c738d5a86631b24ac3884703a6332c360839a83a7211c21a814108ba1b0c24e98e703a62acc72483ed142e0476b3c90b711fe06fc08e42618b8e05042c18331108e1abc36186870ce21ac41308d9f1b2e177eb32879b0a8626a478f88f323ea12a42dc952b302109864238a9104c22aa22e3c8470282561c3438ccd030616ecad285df135268948fa85c72a3602dc9e04687908e1b0cc738ab31522368a2edcc1d108e176c5fd95452a3230b44448c608bb71b2436187f1185a31a42ed85830b5a318462c813d0a8613244cf92890af61a1c5b745db908e176a3f8cc69127231822edc6c308ba561c3d6880318da1a9c2dd88852b4a0f7c1f68677133e2694605893d016a059489e8c6103ae5df42ed436d8e2e08c4207827d06d91f760da959f0e5a20b47e18a3b20711b7e05b877e8d0f043c4dc456593a2333a0d2c0051872376c6ee81a5193654646b58dd5127237320d2c005108e3774357843908ba1b0c6ea81a51bb216ec2b285830b5a37346e1856d8f36009a2b2c6af0bda40b447e920511ea15b4b7141a58d5e07dc2e581a50aa759946e6436d85ca0db421fd66d27150f8649c8dd487371abc6668cc3030616ecad2899f135223d48fa85532a35098622e843920ad074e7008c211a3104ce08889532c6210fcb1540a78222254c79586a30222254c35987f1014e1a8c08889530cd61b1c35986f32bf2160c2ad81f7016202ec298851b0a4a0e6ca3387a90f5a1d14bb2840f317e580c083863d1a0e04cc4d688c901ba1b7c1308f8b2001041e41699c1249d029e08889530d46041c0e980a70cd61b1c35986f31086156c1f081330aca5c44cce843b070115960888953020e074cb5b4133b50e2be459d8b2708ba04ca1f0c1db360a206cb494107814e1a8c08889530cd61b1c35986f3108657e42c1855b07365ccc2138433020e23241c083e0820f6a1c57c8b3b164e041c22e83df2bc604ca257c475360a206c53c42338d8a5f6a083da8715f22c5459d8b2708ba5b0a053c6a30222254c35995f90b661a8c08889530cd61b1c35995f9014e156c1cd8891095e1f740048475115a0d0a053c6a3111a1a8c08889530cd61b1c35986f3108657e42c1855b07361ea43d687dd08ea22b425783df014e06d410a89ad048a0d2406e8887084e10cc416823334e627843a284a9020e0f84b2b967911fe1a1c3628925123e38fa1f0ccc319965ba463f43bb9d0e421483e932b2045041e2b28b46814f156c35186b3115a04444a9866b0d8e1bcc23a87130452065405380290776041c43583488777065435988ad0222254cafc866b07c208f41dd44af8ab61a8c359811112a619ac36395f907361f744568475045e08c40da81db095e21121c0c45d090223f447f9205241e5e8c1c048c9b62608ca422d93915f22c549748b3a8fbb1f7442248918d461acc08889532bf214642ad866b0d8e1bcc3d4822f0c7218f434b85c3105a20bc40d8107081e5384d35826c911b04444a986b30fe1041e08889530d8e19ac2ad8229032a08f4083439b833216f4b0e839b0a1e18da257c6b30222254c2ad8195047a12bcd9b4887a6da012c29d84af0c6221e2435c1210d2e036a1f0c81b07c25884da448458f5a1ea4d438b1322b11fc62d995f88fbb67bc79747d3800a5b9a0e9d38f2c22074cb0e47b9800a3a3c684470585961b4a34fcec70d3e1c1455e84ff23411c162859194820f66b408380d133f11b7e885910d220e1404002910b221a441c7c189090ba64a1235fc0051901190e0028e368ab705444c6811112a65afc229864305e6119caf595812ac263d472f80f932761afc2ad81218d9a048235fc1510c86114caf5811112a65b04335866d0d7d190e0a8898d0222254cb5f86df0cd6))) (q (ReplayFast.packedGroup 6 0x2f4a18bc00519910b660028dd285370014727427f800a2d02108c0051b8105e6b08819902f219c407a8a2312ea08a20d4c8431416613a0a1c4171d12050c7b141a38cde180a09cc00d00320ca48fc40ed908e36f2071caef164e2d345f28b468167211c681403d800a0c041d382b705466d74c7880e30d4203b427280b3034606a41088fa1092e04e419182e305ca5ad496e87390a5e149428d8157007a0f1c18b931d207207b430481fd20aa0a6c13f9473256a405a14dd00f0e9240320fed07d2016413c4308f6a807b4b7438d94490e721e14213832b074e12bc4a9803d03fa0a6c869860d0c923f34a398fc683fb0a6c8768f7d03fa3f3a01ec2d9007a1e048c6403da66622c448583190c1a00f47ad4319a3425a34861403d8c1a00f47f942d99efe3f4c0fe90fe84ff419482588611ecd04e607682111f4206a4dae98f103460a8c07180b30d42112c213827f150204e4862881513c104e6d4f83c7062e0b6409c9b3d0b6a1b1c18c86eb1bf6278218cc139367a4e1c2da42d980ea0b640f6431782622862108d8f10546038c10841a9b1e20a8c07181a9042348dc2ed832305b62a020d4db5d31e2038c35082a301da02cc0d1821108a6112c179924b1f4206a416cd31d0b5a32ba108c12f0262530c2da41a3b1e2038c15180ed01666d740d181313135068e07680e331e20adc18081a304220b6419192dd0e7640b42728ef9205240042ac8cb68423068c20182a331e2038c350844b05e6492cdae85e504fe0594108427d8a7a0d8c29c4211884e1ed44f0931d11de431403a81ed35264e5418b40b384fa02cc2f241a38546038cc7881a3246e2a020d1c2a331e20b8c13f8a8081db038cc7886bf01c663c435081a304226d74a65845308960bcc9259a9f0546164418c96b505ca0b8c20180bf025e6cf407685750b821aa481d8831349e213a354c843309e4bc430840edb44203b481d86f7309d03b61718403105a20c442790c5343e03b42fecb5d1ec1164607198f105460c8c13f859108062a022c8c0e306464b44c7881a304220bccdae859102ca63c4071832304fe0a8c16c8a808b2311b42c8981d017d1646a659117094a5cb459e421183466d74c7880e30d42114c219842705e6492c180827d0646001415192dd0e620b94057849731660f7c02180ab01061cec38d87390f0a512401594cb056e0cac1d385fd095e254c35485910eaa08443eb90a5260a22c44b790cd0532534c0338fee8faf51cc259890b12de1f5c9998f0524da42723ebc78121364e5c7e442118c9208423c0cfa5237e218486047559e0265fc98288b1117225bc489875509ce13f425a85591e351d563aa918d1fde4e5c872475589e24edc87446a9a0124c14458896f0d521e049db875521cd1e067fa91ad272e43aa3aad3b709d643d2354c6a928e6172c324867b16ba3e9a354cff121ce50ac8c445fd85ca003402180af00220adc7b085fd35724024d8890728bfb40ac809903109e222f20d1c0e331e26d7415185b302ae068c13e85e58d520c8a0d1db5d31e216cc6108157025a04bc2d780e30d42114c22582f324966a7c1519b3d0eaa0b94174827f25a2068c86280ed02e217942fe942f0f5917f65c598f08bcb15d437086e70bca18120d1d92b26d21e040d6816d0d62068c2fe4781a7ee27823aad8f10d7f1d6c2ced2370ef116462c88ae70fae2ba22c8c59d18a6164462d459d8b3a162c62a4575835a04e433d43638cde52ba18bc7ad34e5038e071846d08a60bcc97380ff31e26d744f08849267a09fccae87312d69038e0029b5d019e63c4d4f82a3056e0c0435f844b089e0c5c3ee82e505c26814201849701c604b40aa80fd0e1a15d43aa8777025a1ed44f088ef218a0d8c0f0826f0f5a1e0429385e910623a2c7b9820720fd1e062e584e52c6e17944189ae28eab109c3bc87810e6a1d54d4b84ae8eab532c3f8884f105a20c4862826f02e21a6435886e92072173c5ae8f5d1eca3d9ca298f6b0eaa3d7a3f8c0050c2237cc94c46118d921bdc4eb86f48aeb210cc2792f1093a1bdc36487b5102a1bd413689d681c70a8c35f831736ba1f741708403089e112c0718843309e1274c9593b52c19038e1809b5d31e21afc225844f063a0c5c15187dd05ca0b8407183df0aea0cb447f84828aeb10cc3d78aef2a9a3182071cc510c224cfc024804d08061f74d4f82a30fe20e9c36487b513c223bc07186b13109038e07197110f5a15d47c08fab1cd23dec7d687270eae48723f8c005267e01240268403092e1f743bb94cb2c1a16cc3f88843102e05ec7318e0a902f36d458f95bd1b651fc6308849d32564ed23eec0cf02a6637a3ebc59d0b0a2baa35fd8f136ba0a8c17986bf025a33c235fc0cf34c25f0499f98df192209f4354d2dd0e620b92350c2f3320e4962343c6b32462029a2bac1ad2e221eb47cf4551903615d20c0c6c503010d2e40b97c4846b05f47b4817d0d5219242dd86c30696154411a46778b361e7c3d491988bbf4d749da45db8e624b722e3d5192dfd15ee86b8eaf057e443a2b6c6c52a5903960728bfd01d2300a072c0e501ce336a24ec47529990b4639b82d088876a943bf4437884a51b2210c6c10b76191c264861687670014638439b8d665b1a1b8c84d0ded0db608e864486a7070490288e507650c0e750825084c3363ca8c8cba83a3) (q (ReplayFast.packedGroup 6 0x24c444d920f10ca608430c88052dee52f4d4f8421027a308a210c6cb0d6666fca104261a76a06d4a16810f0d4a54642c185ad092e19241308543279a13246c642618d4a125c32485ad0b064ed40da942d021e18242e595190d96361c1308421279a250c4a385411136219cc10885318461ebc35990952e4e5bda356d5191b091a9695195452a321b2c795942d276a2dc409381cb023625d43528c4d109a1ab42d687ff14b219d429e96371afe1acc5b080511a4a0472356d5190d5a3632352d519189a21343528d971b3e1a9c2dd86c10a86640c6c246a58d5a4ed40e5942d024e25d479592a32a321b2c6cd8d8b0b5a1ffc33a83712c6e364c6d08d81095216243524261aa32092c13084c91b251ab635695191b2d1ab6356859b276a072ca16812712ea546408d8f2b16e211dc95195450d961e6c626884d0d9e10fc36e95870e2e19c412c815504620f7c38e84c91afa35cc612811d158a051c68f471d9b0230a46ba811d08b2051c5628d208dbb36842648d98887f46bc376843e8d9f11dca2493c52dee1214b9187a2887f46bc76991b50a1a140c8de843f231d1ab6a8c859b095631344268d850d4b1e6c352813d134e249cac48d9e8bbb1ac44ff415d82a605722dad7e1146a0aca1f1c30907c61a2a2d3c6bb04ea1a2a2ccc36b004a0eca2bec6af10550e2e908967a870b168cc8e42ff8f3a1e6c68e41e38f36330a09ac79d182904be3cd879d18f9009609780250d9e177473289c90f5204d412f818f93b6169a09ac1351cca192a097c1351cca192c0978469004a5afcb1c825f08265302097c12f089a11a401286cf04ba69e412085dd2c725afc663935729525f74a79971f05c904be2268469004a1b3c12e9a790482077cc0390a72d7e04bc50d94192402600209ac469004a1b3c12e85dd300e5afc226814103c669e41208135300204bc9ab413588d20094b1c86cf04ba0bfcb8f844d03c669e4120814103be5afcc0390a71cca613409a85b526b650641c590092402063cab486d285ff11a401286cf04ba078cd3c81411cca67f42da812f2e59078e732814113921ea42da935b20dd063e51780d5071104be0218041340d0096234812f12a604440f18025276a5c54368971c804b078c234844d031e507c179802502021ab44fd8c35138e16620c7c1e308d21134663818f004908e636c8886804b091c012868d300d063e0f1812f12a6044417f80490472063c4fd9715136508e611c82ff83c604bc4a98111249215f211cc12f12a60444024823926aa4ed211cc469089a2bca0f1d3b5025e254c0888469089a078c17f982b0d1a49fc9f380491432034411c843085ff04bc4a9811103c6125c7328a9b23fe2152097c4691cca113409786dd13c626f438e8241048e1a34911982b04ba049c13781dd145e331ca20804f0cf2283493585af29e60e12097d42d147e6e2c09780fb01ea286c17f86ac947f11a42268241048e1a34c15825d024e00540ca97768e3b11a422689bd0482091c34692233056097438e826e937b03ec07a989a804b090412392d9004926ce36884693056005412e48558cf21b644ed93628d5b11a422686ad04ba05bc21846ad88d2113434688bb27cd126e1a8817b2b450aa61548886887b039c35685a308790bf657f82fd00510aa632283ef0d1607dc4d989bd07be603c325884f309e0aa435d849b06d61174b2d86ab12c10aa61ac9475089e09ec15487ed289e68cc1d9449b87de1a2c1ef849b08de0d649b0980b0aaa0a6c14a953305de1ecc47e88d310a9126e0f181dd093628ee35d879d30e9126e38682a9153e0eca141c283093528ce22784312b36638c07e8a14946341a474584ed20b128ae3698555144f48b41844a25b2c64e7a511c329052e24ea510c79b0a5d287e4e790970da5004e33986030026167a142c79b108e1174b434147889e467c14294f7028d28763d887b8942f273c4ed915289470a442514a15884e5fea4cbc21923b92466295804709851986104866080030eb43ed898f101e00044cb88c71231242628092791211283e36493470de1282683b860d20bd27ce8098e75333e0aecbfe8737200127c636586b3212a4bfc4d649e99cca1a1a4f0c6c30372549a002c00531d527760028df2892f001424b49db800a53124ebc0052485273e0029a1a939700145ee49c9800a353a4dec0052ec526e600297d2936b0014bf649b3800a5f2a4c9c0052e712616002972e8cc30014330496d800a380a4b3c00516f125960028b9492c7001471e4961800a391a32cc0050cb1196e002865a8cbf001432f495b800a35da4acc005188525160028dae927f00146fa493d800a37b249dc0051bc924d60028bd892670014710492d800a3892494c0051ca9247e0028bf8921f0014660490b800a3262482c005196123de0028bbe91e7001470948db800a382246cc00514b923460028d2e919300146e548bd800a2eaa456c0051bad22460028dba911b00145d94889800a2d92443c00517c122160028d5690d700145c24861800a33ca424c00519c921160028cdc902f001467d47f1800a34023eec005189d1f5e0028c5e8f03001461b4755800a31aa3a4c0051a2d1afe0028c088d53001468645e5800a34222c8c00518cd15d60028dfc8ab30014689452f800a3652257c00518550d8e0028d9c865300146c14319800a) (ReplayFast.packedGroup 6 0x7747ac89c90af50d5612c93b5285a49ac144c2890d75096640b82b729fa09641aa431393a20c4cc6d910302190c4e40b82b7276a274436884690626322460091032b8e5dc4b7b83bd0b9a1c521ded42d276a122493598b9103d0c4e40b82b708d21b449da89d1089662e424586cf078e0ef4420831328925d5a367c9d10da21b3c209481793a20cd48ff9755144d1f465498e8e866b27442aa428993a21554a16810f066a0a2414d87b30f3a1114012886d0b06163c35287d108be25644a2923d2386269c40b88cf01724f04adc47d18f3a0bbc4d0936f0f02209446a4335804a0d9c19a83b28397210c0e58ada866b0c044e8868b08920cd442181cb1af65a6219ac29b13a250b4087846924021b4c91e899f134e234c46789890aaa1e743d983350fa23e6252dc0b70b5a05924d8c77b13621dfa528d17514a2461c3e4918494a345d452887c3230529463df9174928f31dc6818ce7128e3452524ca4509e23b82523c7cf31c9291651f8a430a0e13bc7684a438a16142490a48ef91de0f5251fcecd2e2e143427b91ac946b41b43df9080945f1bb49c680bc8a3f147c58349158d1e24524f0c9e11a050e8e22783a2945b4e549c984c294331054cfb8416940f2d645d78ba693ff3f948b849bf88e22b720a1c1ad0285250e4a196192dbe26fa4fdcfbd1d0607e47b749f587e60fac6f349e187e60fa467e49c798a2278471349bd8f3645a4b3248578b12215a4d9c43b2f1d251e4239a40928758644a184ff09ce3b424a1cec909e6463249cd38d284602f243cc9930652118c4824855823a5c42429c69126f120aea4295f88a970bd407b80db0a966bf236ec09d015205640ab9a7f12e91a0634099cc8d5b1b2421682f305ee6a64a66459d8a86161478f456982ee68da2a3c43908ba59e412883df114e5b4c11844a9abfa125a247c6c92c0906be2de85c5035d0e6e22894e1073650b49d393b4890b1abc5234455809e15a221fd42d024e11dc5ad95570b390cc642194fd309d0a2642196990396274451641cb8da211dc421883f0f5e092c978984f0b320c244e898db214e111c2aa86bb021e52ac177845f299e0d3c1a8843108921a2a08dc3310d4a046c3688477285a4ed47878f2b0512601cbd38127039627d421f845506da122c22585af028e27243d48165235e3b6c02684ed2331115656195a8887f274408d8e9f199d0cc608d86a51e1e4ed40e5942d024e25d44fa89d12ede5d5479583310462014402787b105c22d82198cf0f0aca4ed40e5942d024e25d44fa8f2b2ede27442058b610f620134ad4425993a231320a3c58f0b36258a08dc6a505fe051ca168127276a072c4ba8f2b1e1e4a8ca8c86cb189a046c24286b30dd204745ff823108120cc208dd42d024e4ed40e589752a32046caa297551e563c3c12c8671023a64a4198c77f03a7644c0e9912b0a1a44b20e9c4f7091d051ea1681271e56546436581470ce212143748c4c828f0bfc0a386bd0f521a94198942d024e4ed40e589751e563c3c23b95452a321b2c626843f03a65bdcb9192652fea13d427b8ee683a71ebca8c86a5189a210c17f8331285a049c9da81cb12ea5514baa8f0f028e074c3bf87b125a23a3c66b8a5519fd074ea168127276a072c4ba951902365514baa92a335ea64a410a81d30d5a11520a3c2ff0d4a051c95193b503961c34a16812712ea546408d8f2b1e1e11dcaa286cb189a12a424286e90dd61ec41ee805123f6057a242d3b5039650b423b84850a8e5bda242c4852ba653fa198c58f0b3638320a3c2ff0d96561c33892a32a8a5464a1693b52eaa049c08d815702aa051c19846a58c860bfc3528e0a8d5b2b0c4d646a59c62190c13089391c5d19263609a68832b4a8c36586b32a12065450d974c8c3b1e6c3558c868c2f1b0469f45b9b4860d5217fcbbb05fe16b4334837085ff0bfc5dd459d8896467cdb483228aff5be4d62405582aa055c02a94e505b6031c37681f28a83346432a8d0a85ff009423496c5234a5464426856b333654fcb7f8f0f2a161d8c31686ff097a1bdc3bc815734861ec46e18e3318b238bca8e8d4684c3090c42682610486542ca8c94fd08410986a8c8da304860984c6d951905fe1a9424b80250c9230b46cb85890a861a9c0be84471a4603bca8644218ad64fa4ccd4261909a090ea8c826104863612130c6a52a322e8a121c2610842090a254d66d0b39108622195191b4a10846c644438d966342210d5190d96367c36086b1276a06d4a16864f0992108430e8617100a16e4b7b9a9f0d311086a8c84208487090ca8c8da284c3090ca8c8da3276a50b409387190d965464358950b272a16f43318a073606210c2c185ad10f23c3c2a0854d0c6e1bfc9328c2d1b1a365cb1184a90f61090e13086dd0d4a54645d196390d5a098441593b5036a172c352951910a6211c61686cb2a3211dcb1c9755285a049c5ad93b503be3c3cc0386b304be2b0ca1a8411048605dc02880430afe3aecb36844290a710e46c68d790caa6112415c6a52a3216b436e989327261acc24b8843185a05f4d1b871d8f36365a36ed5191b4919de255867684c30984324d5191b3d098636086ad0d4a54649da81b504c21ebcb7b8805092e1864210c943241e04f46cb42618d5a09849da942d0d4a546408786c1092e1084d348d96884306d436085cb125e)))) (q (q (ReplayFast.packedGroup 6 0x16b40b181650252013408543c1878205ac26084bf0e021bf4a85881f33350f060b584670b720d2406395612a32003c055939b009a05940ad84970f52008437386e107ae542c2f1872d0d326a7c17d82d520620f0464f8ad91f890f5e0b584670b7202ac02683492a324e6c24b95610f52056cd21936d251e0214527945b256640c418383c1887e13e40fccfb503f23d9a1dfc1b90376328a1a4c46702d616e4233928f3486124421480c714161b2424d9a9f06860d2416992ff02b5047e4a1811e860f2d7422a416b88ce0c1c1eb8843092210a41e080c7078a0d0c0948345077e0f1cc619561251e648c0b591ff10361b2424b9a9f0936158c2b4858129226d9a2c0c843092e1ea49f886490c221a3c0ba8f5913fa1f2c4fd4569892e1ea42bd856927e21ac45bf8f6e8ad3055c4fd456386e2055c010449b835a17bca8a43d7860e213481d416b82d60c048ff87a9365505ae8ff816b10865584698416b860e47fc426953f0f5205aa0aec67514b602dc0ae8162860f0c1c063830707825584233928f3246206c40c856323fe0f5c44386cf07650f5e1e299230766126c1eb946714821dfc9ec87310a6616048a685690db10c1e1e0856323fe210c4168307078a100452987470b310c1e18390268ac7158cc61430787be031c2b186d30e0628041b5846707be122c2148433018e210ca0f94c1078247fc35d83b30b4e206c4168929069248f43ce810f133e269c90288cf060e107cb724703a3fe1a2c44383f10da50f06ccd83c08c2f453c3df91508ad30ffca7398b70efa14cc30189c90ad10f5e64194e5302d0f0630b83d7080247fc23687030ea612241e087468ea71c0c30b83d7080247fcab08747892e1a2cc4f86ba8e07185c1eb84011086558444386cf90864bc44e886af07fe0f7c8ff868b0da60dac49485a7220267aa34ec17d1bb11a1668c87f319e9185eccd86168c930a2c9c1804502c9185e1eb83ff23fe16662cc83b287830bcc2b2809b25ce0f041af959d0689166634e91f30aef27243d486bb0d166d6c36943d788da530406383d7109a0eca1ebc0c707ae213414d43d7818e2134a0f86bb0aee522499a843308da109c1eb84290e0654942cc80c7036a043c30b86c510861e7491e899f134e48144678255083e6ddc3694617818e21341b54599818e21348ff868a8aef15dc0634581917a6dfc4b24577909a15da2bdc79d0f36336a2bbc46d266a109c1ea82a30896210ca608577108a1afc35480ef0ab115de8ff846d266a109c1ea834108960a8c72586bb32321a2a2bada1d2001159623695728937211443586bf313e2182234c8d10f02673c464445f8ea6501a22acf731ede1f1c7b6443f887e3bac3e08eee887f1eec3e38ef0879b2cfc62b98ab1c590ef63df9034876b3544b688c6080031d5c000436d8dce188a1aac7470e961d348784335968638bc62c89d51c150cc68b3916b09da3af2194c17d11590a262e9890884b310e453a896a83bf077c11dc7a90395083e227832312aa0c7a0efc1c908ee0a2410793b50fde114c07f833503be097ca7a92fd2d51083e0e4820f0aca125a107d747047627441448985041e1e4c0fd420f93a208ec12c81f72e8e0a244c281c9041e03741549747108e10ec23e958f11fe1e6c44d99990fad083e22789d1051208ec4c2884708760724be4832513720bb4ac7847d14421e6c47e893f0d52234c14b820f06650a2611d847713a20724bb7849706520a2412c844f06b2387a144c9e3276a27e422980ff03ba6aa212cc8472e8e0cc4144879b04b10cd622a89f88663211c21d9747095e1f5c3c0845b0f360fbcac7423b84760ca60e496a9289227449e2423b839223cc35589d106520cd406e80ff2aae1f744968447066224ec1aa845f11220db41a888f7037605ec1f2823b1132228c47289ab076a599440288432d310cc635581c9066226f42d24355889e072419a80ff0fba037447989d1065211dc49d975506aa0a5c3f896972f2a1aac4e881c90b4a5bfc42189bc86ab0724479879b21ad0cd60e488f30f3627441948323066a07244e8832906da23dc1aa87b30b490db62c08f2b06d90d560e4889108820c8c13988f30d561e6c1aa893b07ca1a143f98933329e1f7424d88e1134a613cb324355839223cc19898e9133e4a240e4942d2c721694087864912590cd6be48d110fe224ecbaa945085131abc423843b105268dc14489ab02ee241ca999acd2d9e256c424831387f65662144c6af108e10ec4149a37135605ec48395330aed0966c8688c881df1abc07789bc83975bd435d41c9804a0ecc19a89d103920a6c3d981ca839311a49da833504b20a24b7b9201079a111c36884951086112c0e4843105da2584b32899f062615d4a9082d886271ecc223885685130cd44e880250f5e0a241d981cb9392072cb3d89a7119e258470883131109072e19881ca8627162452a86ba8513636c421825913a24f7496e843f08d2480419a942d021e0a6c34589290c2e258212cc6d3285a4ed44e886d108d20adc40b831306aa0a24225843f09162dc412c96f727760f1c2098b61023602dccca87d084b311a440b86d1276a50b415b835505120964421831313a2092c3d793dd26221f44148804b008a05942c185992d6225821aac89328b22102144c3550626205c15b942d024e4ed443d877f0512) (q (ReplayFast.packedGroup 6 0x9840138bad035a37342238dd92aea228c4d5817d1ed208d42cd96652e8a370c421989284c316b46ea8dcd1b861b142a1879b0956218c2ce892310864a240158c1f1ad509266ec86a713b65c440768249333a11741308bad0b226a1c6e6879b027a269c4d4892723ea0f841c08c39023a431cb438ad1302219ac69883df01ba17542ec904f02ba15fa1c0c6b329f20e021f0c5830b5a3754a878dc2870334c43598dcd1bb24dcc33a8dc31a5a19da130d7110492667422e843b01da376435389db03ee154cb2d8d312ade0e0459342499b9a276c2d885532e220984698887d049235aa130c9db01da5c444c19a8707c209822a9cbad0aa630e22c2c5b1175a37644ed87ad004a469461c81ad036a111c0be9575113225044269699021a161440288211ede1e142fb97450c321b046ea45f7b63e18b439d94528b0b2eb46ec8025187206b447c40279baa276c6ec85bb187216142fb97452a7e0dc469886751b8637343d080268bef19ac1b8458593b60dc433a8dc30b0a37322ddd51113b516c64ed8dd90b62546454b8b271baa5d144f486c10b7630e46e684470d4e039c2a197e50b16528445788a3138116c66b58dcd0bee276cb5f97452d8a043c6ea8dd90b761a9c2a186c10b6117de6e683e12e21164621d80ed0701154e6ec97113042228c4d580ed0aa5160603c8bff2a6d05762d6815c8acb04f4630425588ea17dcbc09b3d253e1ed4da682f30686113c2a58a33054a159412a837d0b0201ec211981d0f5e16445f88c03188e30f422e83e70876211c23e89031312058c2c185ad0faa1dc4629459188ea17dcbc09b3d253e1ed4da682f30686113c2a58a33054a159412a837d0b02164435080dd18a216e63558b5f11f604f22c8cc5b1892301461f843b108e116430e458184aa0df42fb84752f026cf41798343089e152c519807b084615942c885b90b0238322dcc59104aa0df42fb84752f026cf4227929f0d4203743cd97970b33211c70e45918bee11d4bc09b3d089e4a7c35080dd0d5e1644b4a889f124e2d7a2c8c25506fa0bcc23a844f0bee5e04d9e854b146615941a1807b084638542c0c447089e328442389872f350c5e335822884ab17dc23a9781367a0bcc1a1844f0a9628cc03d84230aca0a9494f86a101ba1ed4da682550b020c5cba38591121e241442389bc8b235d1c2c886a911e624fc42385fa8b23613c4de43178b4a0c5c30d89628b03576c24b829b06d61b1418492ef114e226cb4a42558bee11d4bc09b3d05e60d0c227854b146601ec2118565054a4a7c35080dd0f6a6d342c887d70d7e256448f86ab0f361184ad8809b1246249c1a789a7027a1f74aed89b5111206dc90288e5317a043c12a86c50b21097e35186d708a2097c9da84770ad22744bbb97152b2e2a24a22878d17d515a69da80752859158e06c8430870749d41c144cb836e0c22252c46111e20bb4c65445588ea2b4a1ebc9e709bd0f06bf180a902a6397a1ddd66f14a50df6426802a86db0b7c3bf43498f7e40b2183c09d132d0a3651f8a451486292476742378f3637da0cec0ab2991047e252982d1aa10156845915d0f7e44fa015c16b08ce4a3cab080c7092210a4015840b00aa047c0c6819d367a614cced84ca823f558423380c7092200ac02a82230f52102cc2f877f348653ac10f8429251e1974ca693bd0ac6445c1464055818e119c248802b0852102cd2195612a3205ac195805530ba087410c812d30be158c3bf87a9023e445c11b87ad08aa1b24379868f060e63ccccf8ced07750c1e85c8d0b0516667c859945b15b10a36c168d46846f1ac4a1f9516823f617437b8155025a158c08f86c92a2d047e9b687a90efe617425e86fd2e6e074cc16930719b101560638467092200ac214840b02d601542d682370efe08a433586710e5a047c88b84bd2e46533208fc02b018e102c2d6877f08ce05ac2488429046e690cab08d0b333e0a346e199191a8d015606384670056102cd21956102d6192437b866b0ce219d4112872d02c60594a588a0b0efe516c08f402b878205ac23385b9056e0d2424884293486031cab0928f2a320cac0a0849700aa139405c85ad3126617c0b1816503de19bc09494e30f5a042c29c802b00960b543d48e6b13f632d49c281f9012a21bc4b794d320463d7c1be8ffe80ab05ac23385b9092210a406383d700aa0b4c0ab834280ab119c248842902d616e434483d70ac655843d483c10692690c063928f2a3201540f7939b03d6542c00f87ad0216056c1b69117060d0db6a8582d505f60db42e787a9092e2d7476b94530bc10156ab0846707ae1ea424b816b0b720d242488429084e031c01086e70dc215a416a8055068a0d0cd9e9a9f2aee612c33d4569869210fa2b1d2bd257d10fe4fd843f206101561e0816b08ce16e41a484910852690c063956105aa01541a1443f8f8e3e321ebc4970782119c248816b0b721a241a484293486031cab0928f2a320f5c094843f02ca042c9cd856305aa26041a293eb0ad21ac49f845698bfa27ec51887cb33a9158e0b283d70252042c02595192736125c52792b312861ea47d88c9f2a160c1a21fc467018e1244214816b0b720f5c1a484272a3202acd9e843f2a1607bcabb443f88ce124437b8427018e19ecaf6899d33350f5e1a182d302c50f06233816b0b72558494783c10172) (ReplayFast.packedGroup 6 0xd3e235928f07661aec14d8af512c10d2e184888707ca1a2a19dc33b13ea2c345e0433b93c22e1a198c3312c2e3ae42799164851b14f414681bc866b27744434329a22e06f2192c539128606f2190c7b103790c7e25581bc862349fc0534303913a55d217bd02d0f8640d2178c0e7319d0b4e2de93fc859b40ec14ac7c7206109fe22e90a111fa23fc90286c508ba0c0cb7142518f261eec51a41bd837a09443528b4284a3094413f8d4684a3190c128953f1c1509fe32182511c16544462c86af037a5b14087898b0b2e38c2128c1bd0c86094442186a5168638bc52b89833156116c6a38c5910fa3632128ce2f04a22d0c0de810d0f5e10ec423954c84a31a940deccb904fe06f46a386432a220a5462c41bd84a206f462c42519972190ca88827e837b38bc65c864304a22d0c0de8e0b0ad61ebc22389f71c610946321953f1c16211c12842959c5e2bd47184251859a0a5412842cd9a8e673c71742958c8654fc13fc1bd1c1509463528cb883d307a45788af683fb4b0400b801913d507ae010849683930fac6d441bf8d2a1bca002c005111222f40c18934800b00141948780837b186c71740358c1a4192005c6af0d861174423843b2f7a295c24089b32b1a60bc47e88ff0f2a4814133889b04a25a540df81bd019600d4005885110ba216435a811705e2152442d88dd0fbe0dcc1ab4151aade57f40a84103a8b6036a071c4c1341e12fa049c093078601ec36680e303920d2c502810283931b3403d9755269605c40f5410383920f0c03d847501c607f49cd92ab03d6007cbc0827f02c60a54081972d092e1ea45898ed6852b007c22899ad151109fe23a81c901c60f0c03d81fd03d65e0400f92ab255a4e6c19d9597052a042c0b241fd83920f0c04986cd03fa00242fc942d28b65bdc31a828d0a7a0b34c07827e859b50b408786cd0bf2508419a429588ea10c491c84510f52125c0848ed72e5a2c4a0fec6cd078611ac202971f069652da0e4c0e301261b341e181c908d65c7c1b881fd0bf21a8a0fec3c308d65c7c03d92ad0422516c19d8ce1107d072607183c30821038e04986cd00120f0c03d8295036a0f7c10c81c906960acc205840903fa18d4043945b02c6029c108939501c50abe5948b3715ca478458f40e382c64824071421182c61b520fec28d0a7a07f442186f70c8507f679586cd03fa57e49ca89150d662fbc31b88051c1610ec22e847f2cf223f436288e5076e37a20fec93d11b6240410841c98d9a0a548c992af25224d2c205840909aa1d9cc50828d122a236c1088843120224f2049d2930012024c29e81c900f60f0c96c81b5055e0adc16686430d920b4c0f790b90816102437b95870de2210c3d684bf0d6607f47059055023a0f32169c2952eaa1a94a1083711bde0f7c5a18c591c16211c21d96af08b211f44808d4711fe51fc6e142af878601ecc2888932b92021c364864284eb01ecc28889310765722130c4752b5d024e1e1821905a6024ca0281ef13a262720e4c0090786139414682d328c906ce22082ef04ea63ea0cbc44b317650f439883ba828f4f7498840818d464e74009dae50816004c10f8225016e1dfc369808128de124c3018a168103102c00980b70efe67a41929707260d004e19281c931fe102c24399e9032e210c22581b304c2037407b814702c616bc15782f7316e5244a8394a30a3243644ed86030026085404042f7855e3a3cabd974705ee12bc1b189bd0a5d0bde17b87b305350bde8578eb105924542157c6bf04a7156435481558d5e26f20a3c0f7027e00640a395530641051e07b813f00f20554af3810f01fa515412993dd028e0abcc5b87350a6e19cc1f042afabce3a3c36941478efe4d340a387b884a7094cc5b87ad3352287a129c25327b21dfcbcf86d3061215541b5868b0b2624a2129c2530701098618f816502b60bd417b810f2bce04fc7c4807929ea0c8c42192370e721cec2d7853b0ce619b44ed826105861ae4424855910c234fc35441b3864a072420599e90366056c7c484a28367102c19299e9055e51bcc7f848707be065c22580fd01ee3b94682831105221c0437e86ff27ba06cc349868d08620d3cd018605333e218435f88e30e9106ce420881f31ea64ecd8c88bb1ada06ca192d8ff0816121ccf4819708960bcc1e0855306ca0c9407e82910dfa5cfc416883131760bcc07e82910dfa5cfc37f80f728de161400c809b30a615140b7815503664eac2cf81a51286190a2c2c2f305221bf497e973e86cb112cab3873d0022026ca7683648aa70bcc18f832101ee53bca24973f2876026c41887b525ba15140d992fd0e76063430180190ce60acc50f43c185e667a41e044a386720abcccf86d287c3276c86c86d284a766a412984c114390e064ed84c5058614e44a185e484a719cc3dc84c1128509064ba85c5060d065ec7f844b131a065ca7c941d182203fccf496ad0d1e1a34120815b0312094c243840b04460854ab682f7267601e431c826189464f74b918840832f2634b60844b0ab604440cb95dd080e254c07c947d327600a4721822713ca1b6a124c46b13e508d60fb8f311e6e3ccc79c821f05123c8a0bec6b3135a0914bfc806d26c9009e01382490b0a66740be8c3913b615ac3d78dd5088e2c9c4fb8dcc82fb16ec12440278492276ca8889db04921614cce8dd91872))) (q (ReplayFast.packedGroup 6 0x3004147847a846b4c1c66a4115801608943bf82bd256601cca08860904960f7c9298e5b046a0f5c08a42bd870a0af22fec5fd09fa140483545fda09e141c82645e585b241b22d3c5f71611159e83f90590a02421a08ad803260e045457e447ba60e60b466a4419808e038a1c2c38509ea14048254385a0ba13ac82743698d1e5214a81975e8467146c28a85212619044e83b860f1f75002e05b85a70382089405b811312a60ab41ef80830466002c70a824f888e0e12005c3df044a070415680b70226254c119843908ba11ec47e92052db2002a119c6c30106093c22e8419022e08cc1b496a08833295c62d424f988e1aac62485a30d86045c2a1975310fe481494488f50ace093a089c2ad0382086411283df0bca17ec421811318a208cc63441138bf6210c08998ab1c29052e07381170b16052c43f8881240a226c20c9702822717ec421845d2cb2697408945fb8d8e1bdc9bd851b2f51179605b85a79676186c5a3454b8d6258fc363946b0a2a245431c44e5808e12fc239c6b1344510ae363891525ca17620dfc691037d0c1ed9e944a83a71b1c0e9955e857b447489684e922850ab60e08687043e1acc1228427135a08940ac80f5122a0c1a14bc21f044a08640e081750d960974239984d262509063d48f091e0e3c4c78882bd0af505d6365825d08564c4c0548157143624540ba420d94123eea0e0c1c107fa1004106864b04321b4c322868b276a0dac22e9a6711fa4814bd1829a841b1b4c0e08401041a213c97881c0841b07041fe84010c8a1a2c08e941d28ce646435d41c1b01e192c0e08407010202dc369877f139e519c2d390aa8383103cc07864b0382027405480b70da6086410f844f048208342558deb1cae2894983420d844a0864369980f0c9602dc04e81c10482113c1c3820d1bd651f43a18b0701360c242aa829721a6433c27490cc84830954156420db01e192c05481c1089e25d45159b3d0a950706c07864b0bf6103c3228241043213944e880b706121aec1b585e5125207041eb820d0535179611283df147a0ecca0489608483086404e80a9016e08940949b3d2c6609046f589290ca6179481745fb8da6020c2aa970d061113969da8992812b139404a45f989ca1962281c4e50cbd12ce27284b28963139425844d189ca134204cc4e5013106f628181bc8bef1dc40de45058a0a06f2280c5010379163e2c781bc8b5316a40de44ff89fe06f227ec4fd0379142628481bc8bdb193c0de45e58c8e06f227cc4f9037913de27b81bc89eb13d40de44f389e606f2278c4f1037913be27781bc89db13b40de44eb89d606f2274c4e90379139e27381bc8a1b14340de450b8a1606f2283c50703790536362814c86cb0d9488642eda57a0bb2000c2b900011766335882a8a2f145c51745cf88e223ba2a8c6cd0aa104e6229813886235b2418845bb8d562d7a2bfd4b10afd117eaff8a46832b07dc45241898312065208ec47902390f7607e83dc80c7018c22f42438486077a168c76105a116c60a08686866f1c3c19b44fb8e6a246217fc2ff03bd0bee07e8d5481af035c17d44a587e60fbc1f48ce8890b2d645038b8286a71acc4d68043245d0c6600c919683a71ac4ba785bd242e1da42ff92bf001a55f2042c1bd0b9e02140e942d989f606f213fc90b11b20b641a9878084cf264c23f88fd04ce0c6413f888d090a256213fc35104fd0c664b38485123d09fe47e84a5063209fc44445a5920a22442d2893b11ee1f7436297748b3f1a9c35787548b3b571491a459b9f120f8c0d54593a2123a5488745918f3633fa2c2c6550379119e179844b08ce10c22bec78f0d31045608a9b0f18e5045608a811719c5023e04781bc83d31ea40f4812f1e05154e9a685530c2d15669a38a2c8aa74d343e187c922ad152688582011fa915161f78b26866306f44528417018a0cc229fc06f2fd2400c0f641f3846207cc24b453db2e614f20b6c16d02e214e229ec1bd0ef2136c3d84539845207aa297d6ef0a9a035c0ad44d58022006406144c98e1a6cf40b044af867648ec45242f785ee40c2255c70d3645128e06b816089271f14888448d947240a223ec9b107a5082e10581ff1fb9114629b84378b9e06f21f5c76d0ec20c921f1c01f003204fa1f0cec11f2e081c8bf43d38d3e14fc0de43cd837a1dfc34f43c18b3606f21b2c36522110eee88687cd22110ede299836c870340cc1b99030869340cc1a4903486e71f2481643658f8644421b1c4df160e01cca8186c7282251241abc43710810b7616e877e86a709fc2f6400ba142002a1a7c1bd35924162009c013309d0cce39d931485db4a4c9ff8342841b2dac0de401388d6210c00986d32b9e210cc07864b03be004c369951308d64a3c345836b07660a6c44386830d8a5dd444c8309240a05ac9768554836713240de4013841a11acc07864b251e077c345836b07661abc009816b25e2648c2aa8929155a221a009d80f0c96077c1b5820d05361b14345844108d64a3c1d983e3061211841a89775110e004c35d89c90b4e12440d9857d085215544ed82ed12520d4c465978512c10bb615b866714da0f4a106c2b708d6603c325928f03be11244e295e9091a0dac44383b3061211840db834f04aa1554bf382971f9607bcaef86cd0f5e20f4402820d11ce23ac44d88d72d2a0ccc06e82ed2e55) (q (ReplayFast.packedGroup 6 0xc8c32f94c303ce283402380ab015a17342ea465f889e3a4c17a816502c201b412a813e8cb3175437682bc8cab19d4d3185368ca71acca7c89d93081193e37e84e1002e4afa0c2c5fd030a39e427e8e80830b142c82884ff0309192635983a88c8f04f46a8439f873e3932322c2c31a05190e190922b0c3909061ed82408c67508caa088408c3b187431984f509f23b8a319ced30a1a46d2317c6c70c0e63ccbaf461d9dce475c27b91bc87830f042c78e3e8c37186c7718ecb0a023b9a30dc61b234614348d3461b8a0a06f48eb45638ac61a6230bc51f0ba9183e2a591a68c174024cf2803f1d890fee1fd83a08c0b5c54bbb810a8bff0f9c622451189f239f2270c6ff0a9904d660e879f0269038e28894a501c613822fec1851cf917e673f84f51cf517d674083071cfd159ea58939902c90da62f2866b03b60ff41b4822e8433159c37585fd043117968ff8cae8bab11842ea905109ce417a2eac4fd0b8313c482545b7a07e40f427590428b3b004c51d455d8bee40c22a5c50109d246f2265c1df09960daa2a4c0ff29e5142638794d12f2900163d68005035a276c7b844e58f5a00140d68fa889a72dc44f68a0c88f7449c89984ed1d6d118682d904d09d641b2215c2f308da48ecdbd43e58c425c8a177c2ef26ed0f5e21293d6872f3f8c306913286f740bc305902a86df4f94c4b41c9890a072467b83e519d507265d781c8860f140473c42ad8efe0ca2135c77f0579098e73d84e91cf108fe90b99a10c010446088895283870b5416d96a2830b41b4282904c82cf5c8c93240cd881200d2065c66b24e500b61cb81b080430af402889cc80370ab48b78609055a0c1ca4783d70ebe400413192bf2932003402b842b331e006c7528eaf1cba39b401f872f005a398401085d302ce196c4a589492506222c2fa888f096a4fbc0c280cb019a4fe40e1855d06de0dec6a68461114100b63af877900361d7c95f800d331e3a94397803f25663a5ca4c8e6d1d5e005c13186ff0e663acc2e8802d0a9a09ac75a847b27a207dc11f988884d717441d887570fb621dc4c8928312e21e5c25a402d9d5e48dc72c83051ab5006e3af92bf001a663c95994990c12523c0de911f1fae3d04866826b04020aec93286ff0e66448c00d8f8508f63c2c13b88b3005911ee31786330ebe4afc00c80170a9a535c24b84090efd09ae018911f1fae4334892872905760ec43ab826b117e230c966895704f221dc407836722461f649dc442b855a0f5c73a875f257e003400b92b3293240049e481bd0062172c304911f1fae433439482010576125c32d961d12964b3413b93052d163c2a183c3070e6a59ac1564419918e25421ebd24705590c1e183850905b23a92183cea9037a4462156d02b09ee13a47528735055a51243bc42ada05613dc14b90011d5e13dc2748ea52946396439a96611d621d4493287790efe3ad43b082b70c163a5c13b806b116225bc98484d305390a5e14b8ea909ee44a214bc4ef0a123a9a148c911129a17e20e3c1c70a050a3e02384c10dfa137a125c0bb006909064ca83d881d7004c075423389e2417210cd0510bca41da048cb070122058a0f4ca59023507962ce81e483a7411c74281ff1f7d070677491cf09e646fa0d1cba9034645b43099180834718344ff41838a9239da0bada8715921eb47b84115968e2bbc5a6951d1629044e1549048806b044c0e0800b006a029405b80b1080e087ca918401044a045437b85310ad6666c21098512e4655841488109061a090208ac00b109a0702089c1c10016089410c8112806b089410c81c1001600d4089c56b06e2123c9d9868f2ebd00d600581c1006a666c20093af0ad6213401594bc806b002c0e0884d044a553c0e0400b83820864112821f006a002c9898175052e5e4a005c0350346002c0e08219044a087c2db8f6d20ee04540e98cd1041a044c1ed9038822b16dc66685d50ba64214d13905081b74154ba84035814a02dc00582ad03820864112821f006a17ec2a5884307be4ed406d4035816e002c15681c10432089410f83df12a600d48a5851b0dee210c9da86c9343e036e06d83fd17f632cc65381e308b25a1a06dc7ad333a3dc45fd8ccd0306326a01ac219276a089411993d5016e002c15681c1006a5c8cc38840f0f46036c08a882d105e5bec97b82f33006323208ac44f0d921ab408a8475099a5e1a08ad805107d036e08481e8806b02dc4a9800b0382086411283fd01b6092c08a85dd0069036e1fe80b712a6002c0e08219044a14949b993670d62036a125c3fd044a08640d180b712a6083410f8535105a092cb239a29051e0c1c30697f4860f3efc3dd8fbc851f41843dd906284970ff405b8953001608641128035b33a1eb401a41a38016070410c8225043e1dfc05b85210a5614c448a975f12a6452cbf993db07fa55140d180dbb33a00d683e80351f81002e005877f0496002c0e08225043e036c48a84e4822b1b240e040db851e002c1258047104659cc08a82ad0382089410f809d02b24e6426092d1064660b423986fd0e7e1a5c2e08975060e036c1589975260e047466b428f801616ca125c24b00161dfa125c1150016089458382bc822b002c0e0821f0832089410c81c100160da4215877f0d8e0af403996832a06504495984df2c421bf4c2581150152055c36e8f9d3006) (ReplayFast.packedGroup 6 0x8a41fe84010efe029cb21994d0c1e19ac11486c72ebe0c8434b8ad50b550546b21866b03b60844114865d02a1084697881c10dd619ac36381db06d229cc0ab80a935f65a24baf86970b8a16ac134897482a3076c0e085870cd64bc470c86eb045e08a419083fd08020844307994d02a2069c3d4861b0c2b3a3c2bd460fa8226c122c3c77f0806006c25c4211878a5e820e0c1c125e104de93181368383161c108866b0cce17b40e08221109e29c43e945ed880232ba0e0c2110cd6213c108866b010217b433381db0382183c53782e707b24db431483248c1f4acc192874305d50706108866b0bda199c2c3860f256629cc4e789db0381183e335866703b60f6431483250e861c122f6c29d360912e62f084b90ef10846bb281db04226bec1b4c403006908460ed92b304220f6420085d9109d084640e92bf06d20e94108436983b609c4afc939504520da4ca645e18efe006c9324587ac8629cc3d6457d809a05920d0c5610efe006c23a9265034220e22b1d92f00360b8a2b0d7b30abf006c3bf413182621852164d0011dea49bc16498b51e21156e3a093688a9744cc275912689cb1adcc2544a5abfa156a23dc0bb030d077e0ef86a28783276c33c823909c90ec60b280fb02c608a4a84807935690dde03c832484bf1b1414d419784aa065a0d0c75b29a9062613286ed04ed04ce2b1857c82231b4434c40f5804a068408881510d961acc0998189135a091407d80f51426161a088c11103430ec41bb86a30342097a1d8c39b06ed07f60fe870909b5072625281c886ef125c0128417204e00940ca43638d661b2c2b0411183be3cac088432f89ee13d42748e752062509c814431f844a51da14ec75b05331dfc00d8778850b414c84084eb20c109e626f86fd02b20d8ca6d427784ee09e48de84e7239909e627e84eb235d09de8d3918f09e24662132c2650a96183c27a918e84cb468c8eb84eb236907161d096cb28e903c65778af9168e0a1459d406388ba071202bc79b1c81006e1e080f10e6a1ddc2af82770e6e0f04078900900361cd439887330eee1bf415b805722ee46648e890f7007e525c458896f04ca137c1d28edb1ea64f2c3cc806284cb006c1e080f10e62015c8bb873323a21cdc80482b70e6a466401f9497116225bc3bb85e080af09dc078801b07821ccc132882d00ae4424868913d056e44a489f806b0d7d015e13293dd065609dc4168737078203c4804801b0e6a1ccc3bb86fd0e360adc26f916f257e5264305860900ae0a7414c88bf11864b344ab827906ee45ec7f3917d0eae1f6c1d88810853b437c87d8e9d1fa243f40ff83af29b10a6614c829d0eae45f41d58ffa84cb1cdc1e080f12012006c39a87330eee1bf438d82b7063e137c1d2916f2932182c3048265065e11ec0318f4f1eaa2a8c796447ba1be43ec74e90f91fa206f4879938d21fa1d3c1d7898e80c7018c76e9179279606f48ea938d238d0cbe873919b00c63d42132c8bf259a09e423d88bf259a09e41bb917b21be3af48bc8f4f1fce06f43c1832f04ca45cc9c6917c86ef0ddc839431f8e6e0f04804801b0e6a1ccc15b85ed117e4b3418f45ed80360f0439a8777056e1786884911921a244a4274806b12d24edc89a890d1fb60e9c89f862d2e4511ee8ce916684ef0f0407891410dfa1ddc00d87370bc20b8426f83c101e2402439a87310e660adc23d88b112de44e43de90d1225209dc89d45e1878203c439a87770abf0b5c95984ed8d3e446223dc2b7063f446401f9109292e44f2182d127226613a48a640f18eee16cc078847b02b248dc3678305109a2722182c0f108f6056491b809f016a055c36787770e6e1cd43988733109e50b4c168d51092e1bb41828a290b0a17b435285e0860b04bc24b855f063e1784812860313b24d7c2f681b91ded044e009811281e311ec0ac923702ae1b3c27687370e6a1ccc38d82b70dae40a480088211e2e3d342af830501e11b5e99c8d512052157c78a46d5a23e44bc27491448d9f1cc481946a5a04a357223dc7770d4a4acc39a847a8d4b006c3bb86a489db1ddc0a085b288f739d423d902a84c7098c73f8bd709da4172131c263037a13dc82546bf921a0eb43ab87db10191ae61d690388d6b44c489084e9228d1a9e10d8ac715ad1a9637e9aa4896b00fc25a4625994e379cd388dfe8bcf211c6f343e5908e388a13bd4d306564f7200dc3c1205a09dc16f87370eee006c81742778eee09dc8b7938d0c4a0f949ee85e70dda517a2f3c77704ee0f949ee938d326245ba1f2c6a50b5d09de2f382b70eee0b7c16a86a70dda1b9c13b86e127ba1a6405e87cf07c9179e3bb86a70dda127415b82df05aa1b9c13b86e10e6a1bf438085b313a2267473a86990c42207c201867b092e179c0fc847b89da40a213bc7370e6a1cc437f921908f640a413b88b112de1ae435a8eae8d7313b481546b59d2e3a9ca69832b0f7a4f747584277a0025a3478684ed1d5e09dc72c46a78eee16ba352c6ed271a127234fce7d09da416a34ac6ed0d2302f424e93dc8d1339e4279904a8cef414c27390608b531efc33b43c18eee0f022c7c5a90b1e2d2a32fc65f0f7e448427f8eb08cef448427391308cbf197c27384f31d95197e8c784ff1da5079e12a844f02ca0584749806d05ea079c688813e83cf113c74982f502ca058403684710d92))))) (q (q (q (ReplayFast.packedGroup 6 0x16c08982d52982001433285bd321e048c3669b352abe0484409924f26d24f24a26860333e6574410587908227044c04cc09700ee0b5404c4113a7c601da075c5e5195e01dcc6e8077012e0a8c55b81df06d6155423183b3002615e42344077995e025cc07864b00ee541c0cb81ca80ef025c1688caf109615dc04b8761195e603c325816b05a2112cbab8caf1096603c325809705a2112c2a4805b0ec21dec0b582b1063267c403b80eb0e6a4b1cd8283c10c065d740b140eb812e1d84a1d82d1195e26dc04b87612876004c4e4915a81af213c35440998226016e04b876101ae0a6402d980f0c9605ac657405b85de035c04b876100b652b4ac0840101320ac4bb88019001a061a04cc0d700b60bbcc078401056e020423c83a703ee27243d4910f1d5e02641fb887280b7025c02d82d5056e603c42782d105de07dc3b0801301d63adc88a8031013221c4966949722c20494893895d229a04a4289916313ae44ca094c01b01ae025cc07864b07a268ec1169368824b5a34180859c80b7603c427809705a20bbc06b81f70ec2004c98f97710ef650ec7f1873522b603ac75b9133224e1a94162805b222a0f148b140d7b01e192c6578081012e497c3b0846b24ba051c00d82d5135e1de40f292af01ae056c0b281290a5a27243d481f30e2e063a06bc137012e1d840a3801b0ef2603c3258caf01ae11ac92e82d5135e0794245808103be089c71d87170f520c3c9d381070d9a0494ca44227b01e192c0408227277a4cb2113c1df061d04de04b8761028e006c3bc8caf301e192c23589af05aa497492f8227045e05dc296867302ca276c06e83b30026167c09b41e58032003403d847a828f32bcc07864b08d6497404b808124be1d84c5a82b330c64b1c0ad8017001a272408596c113b6422206bd80f0c9632bc040809724be1d84a899507316a0acccdc99db02b5025e0f2814701ae077cc07864b0492025c0228737089e099c04091ff08d649849ec877f26225ff41c3949d1e6a028434981ef361210c2133c1e504921cdc133827f109e11c4bfb427f83ca08e2133c2ef01ad092665780d7301e192c0f2814704921dfc056844b014212ac0b5855503be0f8cc01875b2ead09260a382490102112c0f280d703be603c325846b24c20db41db84130a4202b405084ab04ce1b342e285cd0c7218dc95593db2a6d099e0ef8497139607bc7dc8deb0db109260a3824903ca035c04182ef0766004c0ef980f0c9626e4223832d11fe0aa423a82550b4a099c13f42a98026077c43c847f2e16288c3f84249b01e192c229854883cb006cc07864b01ae02e43bc875b0e0e178405a82df028e077c184867d066a0aa40f282490b9d0aa60ef89cb03de3fa4d7282a8828f035cc07864b05de051c0e5801b05be02e43bc85e10e0e1d6c3af82e106136b7c79a884e85c3077c0f7867d05c1093631384d08397618c0e542398026213c15484152229051e06b94dd0026051c0f2974914de15da0f2d80f0c96006c16f80b90971051e06b82ef03be603c32581e5109e11c40a3801b05be02e498085e11e6a09320a3d80f0c960794427816b01ae0bbc0ef877f109614ac29998b7028e537c30189db047245220a3c14736090bbec07864b016a1b7a0f2c1b5195e077cc07864b02d611944e29923251e15541d992f106d6125c14d85a108c60794c3788d085c33f848a5896c849b0f54124c35f07f1035ec07864b04920b8465780d7089a1b4c16d85490475035e12486d307660b84657844701ae0bbc040855507be077cc07864b07fe10141b5868b110e0c2426583510d06093444c42ef876615543b786bb0026603c325879d05de129c1c540d785c21b3c35f82db01ae5a6c2258cae81af035c35d412388ea048a06bc6cf00261e74846980f0c961e7422286bf00360b84367876f0026077c23a884f02d6102c24486d708aa1b6cc768345068610c4d9e98330f5e20c43f480d7092e1a644fd869b009220a40b289a70b063c7236dc6bf00360b84367980f0c96213c20586d70ef21154a3c842f0db6170c36688130fd6517c3d694ab0cca6b740b1928d0c6d1b6e35f82e10d9e603c325884f081605ac0ef89cb03de3ef236bd80f0c9605ac0ef87750f6e19f44e5833503de3ff2367c7310d9e1b4696e8dbe8d9f300464484548d53004c88a46a58f361aa2170c6a505c21afe12486d28227213c08946a58e6e603c32586a50d7e11ac245844929ca0a4c174819d17ee07ca35fc6a500261ade4278a3a8d4b6b9465742bfa89250ea124c2b70d4a213c8098e75057e0aec12490011062527439b90351ec21deca2490330f7e272481680812922125c103902e8d4b004c81d42bfa026409c15f8e748d4701c44cd469fa6620b922bcc9610af21aea09bc137244d19e63af8aaa8cdb0a5c75584f32255199ea5393068c5b433415d8ea48c1f663c2bec0470af908ce835823320ed17b6055857c86df084c1b745df939607bc7d842e985c20ba402796008417119c3d44201a05e08047d841838106082c0c144278f52272484443698e766ca2134c5df2859090e2e2975e8423090c58e41c18cda2a520a8c15125e217b44279457084e578a0a8d2f10382076c363866b0dd60544108836935f65a24aaf975f008629cc34b85ab062252c42c382bc8423054497881c10dd619ac0ed822f00c2) (q (ReplayFast.packedGroup 6 0x167e32980048b3b19240024317862e00122c1c655000915e632c80048433086400245778bf600122b5da17000911ce23980048ab350bc002423f847e0012247c48f0009032e06580048aab1a1c002435386a6001229fc53f000915263008004837f06fc002427184e2001224dc49b000905f60be800486fb0df4002415d82ba0012015c02b000914ee4f880048a5f176400245178a2e0012296c9390009141e4bd800489eb4dd400244a989520012277c559000913a6c49800489cb1ab400244d1922a0012265ca0f000912e64298004894f1774002444388860012252d85f0009127652d8004891755640024421884200121cdc39b00091216ac3800482f305e4002437186e2001213ec27d000911fe2e3800488f7127400244698b620012233cd2d0009118e43e800488a728a4002444f95620012226cabb000911165478004817b02f4002442ba7260012213d4cd00091016505800487ff545c00243f78dde00121f0da5f00090f66951800487ab666c00243c9abc200121e0d53500090eee80d800487672ae4002438da04a00121c5d53f00090daea91800486cb46940024361b42200121afd6c500090d369c38004869757f40024335abf20012198d3f100090cb6a7080048643542c0024319a6e60012184d52f00090c1eab7800485eb26b400242f3a8420012177d39500090b869d7800485b34d1c00242c5a6820012158c7ff00090aae9bd8004855315ac00242a58d8e001214dc6e300090a3e3708004850f198c002427f8ce2001213cc66f0009099e335800484c319a4002425f8d620012129c675000909263658004848f213400242458b5a001211dc6f7000908e637a8004846b1bcc002422d8de20012113c6ed0009083e375800484171ba400241e58dce00120efc6e50009072e3598004813b027481741c989ce413a04ec09d205602dc19740a98152416c274904c815313bc16c904a813b4a0400280b7015202d404e81c90dee561c37888430ace08620e4c005104605649d992b309be3e74a248279300660b41918234835f08ac11480b50069068e0d1905b0a0e417a0d1c4ef09ea41b20cbc1972236141475541978a1a0c1a0cac7870a5d06469d9828f223e1eec890418f93a600120c3c0050f9e1e1449041478a3e06940b14139810e105c1b2413787764452094c6c90009048e130800482030014364810082270504800902d205239d45259012820311d42b040f9a58a1dca075d8a52a01026e4018026810f06544af4015800a1acc2298245000a026c22982f3002a11b445d8360802b021c04d801505661c242eb409b800a55bc25280eb2fd6004c0438015055603e4206807100f601fc00c809b08a621f43598497024617cc3378331048e044c080412392a6048c0d1409b800a114c3598245000a0054ab784a50136003403f807b2fd606bc331975e813700141b08005010e0054ab784a508a6004400c85c5032205a404d842b0565026e00286c70ed61db43204087800a114c3598245000a114c04d84750d92005415282a305e622ecae88c350d42021a092d5790009048eae8809a8227023c73b4101800a254c20894350dda1b8408085ef25fe282a00ac0052ade129400a80130c9904063d681ef350e2b2c7f540ff8c22001207cc1c9090903be8208fb30c1a40fa075c00508a655e200ac00508a61acc00a824481af14ec190406fa552001202dc9790ee5005601e8005002a04049544015800a55bc2528013082e001422986b3048e03e4179846d2ade12941a28343002a6a7c1ec842b105a20d42f786f280275444002c005301e192c657816b0aaa077c1b5829b155e2582002c06f00b607dc1a580050822035a002c23b08d6498400280130f362582009c06f0026016c0ef83b306d659ecd1b899f02f648144a2825f25dd02663b2809780a64afa002c06f00b607dc209846b012e1b3411d844b03be603c32580ff340e4a3c09c994f34324aac2849835369a15544bb94290476016c0fb8005301e192c04c8f35249e6bcc05c81570cfe19447a24099b62a598c090409783be016c0fb85de80df01bc657405380e6014a037c09704760014009980f0c9611ac9f180eb23fe6b94ae4806f01ba03fc1d9866704a501be075805b03ee077cc07864b23fe4e6c04c823b01de083c00a92ab00de056a077d80f0c9608ec0ef846b27c603ac8ff9ae501de016c0fb81ef0d9a4e6cd218099012e113c1438391290e0e1cd039795249e517c27185af24fa056cbff964709c903be04b95c903be026411d980f0c96044c0378a33285208ec00283150cce03ba089c09904760014c07864b02ca058c03a8a33062a667c077c6a5206503aec07864b23fe016c2658fb08133603c3258099002e007c11d844f001e12ac17a846b071a498204cc23b05ea603c325844f01ee492c02d81f71d2608e204bc23b301e09543254081a5260c9203bc7c322bd016e443807700261adc02d8077301e192cb56994f0026213c1a64077892e4e7402d849701025b043d689db084d016e44383b3195e004c04086bb053603bc4b04005812e01dc16a81df01d6016c00281ef1396044c1a58fd4800b025c3b082990132044c075807705ae0b5402d81df08d6530400286650b7a643c152812307924aac233849713921ea41a583e0824701dc00d809908d603ac04b87610532) (ReplayFast.packedGroup 6 0x10642814103808e01cc28a80c081ab075425640c98af60394789404d809a035429084d70ebe51f4177806104e2099c11d80c91d1a0b4439b86350ef61024692828104f6580c2a7828333820bf4419802c8193099c53980d50972013426b875f28fa018413880c925220acc23a84090382057415396030c6a47f408482f9020661a2064c0d5009a1484289875f01920adc3bd92c70e36099c30481f721524364800862d007e174414884b28193035402685210a261d7cb388267047601840fb877b258e07442bd8e67019254da0e8ce8320a6408483c81d12111075693b850283a301749fd4113822640a42ab90328337133479f411f8646047a06ac04d019b1d7c14c404d85de018413382a509a218dcd1d80cd09f652bc0e4857d009a65dcb9680d4819b099c0cd81d130e6006c066853707990746152826709a218dc11d947d00c2041c09092a10a6d066e13382a50336134431c821308a2072639a84ee835338fcc558c688303385459d824f18a1018e152806282430a9414c85e1366104162de855881b7585434c40cb822a2c9a044c2990bc26b5a031c25f05a50186133823b01b6018ca24829900c20324090406184ce0cd403181c905de036c0d49449053214dc398847d00c24eb43d485db0d36134425c8271045e032c0da80890302073c13382a5274e0bec02494d7063604142b199b32c7a4a420c0c23b02ca5cb45a3884315f22bbc5a586c50302091c09185471b09018e17780db035205dc13384d10f260a941e9821f042614bc31c94030ed201cc0e88063056a0a7a0e8c26706e1018e133823b10860cd434d82ef04e207440ea91ef00c6385464e8cc280c7162c70e8c6900c6332a0eacc6d14d639020e8c2a504ce0f4c04e823b108609c4d1b8aee806f00dc1d59b5881e30eb41fa40db81b60bbc9d640db81e2099c1778369054a02743c982710476210c17780db18da39045358b4c83935124a1d80bb05310516421821881e3099c114823103aa072417792d30afa64d413887a90e760bbca1c94af01e2112ca7a40f187be051407841c984ce08c41ef82290126076c0ea81cf09a20a94d22823b10860cd434d82ef04e20f4c39885db275a1ea4a24877b0f461de4501840b08120b6c387863508aa61a4212845729ea0374386813b241204ec15780db33b2600c613412182421ea20d4c05125a50486133824b042a14bcd70882d05de09c41ef8247360a4ed4409882f081e06a41ee8049024106a620783df03624b4c1e9873104da0b5422a850907c60c740b18121ae5a03c2064c215054a088c268863909ae14bc0cd818b072220bc064838926761ea206ad82d1629034624e80cf02c5032610a82a50446134431c84d717fe03241fe84090b5a062c0cd852f043e048441783892676035406881632e5a2c4c757915721ae400489c8f49057615ca0ccc4e909161464d83418d9e56251a03fc267054a02740ec822f035e01ec9598151329a0c1c227818d05ca01fa0c6c26700f6014c006815105160ee402741798b8a186c10a807b147a3a3492a838f0336062c1ca8745031a12ac19b8178831b4c1c2bd417989b2014cced96a52c81057e0af85c500f6013c0d7822f03ee4b0426d80e10dfa526c0bc84a933b65a94094863282f3136c38392c1001a00640d881cb025207f20afc5c500f6013c0d7822f0332067c08d92c101c2676c1c5840e82370c8403fc247081d013e03f804f035d01fe2e2807b30724fd403e840b0812504495992bf25ea0b9437e82a5039e075431892d100fe0a4c007804b279e056c34c927d0352086203fc70d06ad013e03d85c5045e1024205807f0e121bf43b4876d10160b9430d804f05260c1c3fe811b071a04740e4411b83a206c4152816d0c7501fe03d92bf0b8a08bc205840907be05dc03d8019001a01fc172827325a2186c26d82a5023606c4183844f196a1af44218237086a0d441bf88df11fe4c8208dc2a5071a156c9d5407b8b8a035c968815f05d60b942048403081605e430e807b0cba202c10a8199031a1c0437e8711023a207c35e83232d4a1c343d293dd0252210203dc5c501ae4b440af82eb080610240d7811b01ae4b44172807b03ae42e40fa84bf02da11ca0ebc07b010a097c11f83c10b7a4aea0bcc5c524565124b7c94f1032a00440068ad5255e274411f81f5054a17a20afc15f0b8a035c968817903e6197440594f1244a1bf430e81d71ce215ea0ebc5c5045e07cc0b483232d4a0bec0eb9261023a16d4739859082f3171406b92d1051a05e42bf825f07fe077c244855d0c86187456a84bb009a4b74a2494b70f46056ca7a8789084a0d140f48f888abb15fc968879306464cdc07b873f09c215742f581ae8abb1e4c191821503ae54dc20744898b8a0a341ff81df01ae05e42bf825f25a210041be848902365ae4da8897d0bd616f40d790b91182190c3cd8e8f1a1d0ffe2e280d702f215fc09483fe83931e6c70a41798b8a1ea430e855d0af5057e2e280d70696119c0cc96c102f2057a054c0a90391171e2bc823a860b1ad436a87bd06091716094809c832314040c84269a8922aaa0e4d12b039244d2002c2690009090e121800481c7038c002426384c600120f4c1e9000916c6d1580048b5f5cec00245ad8c5e00121b1c3630009169634a80048b431a440024189831200120f3c1e70009))) (q (ReplayFast.packedGroup 6 0x9140ee823502da035c0f4807f009e136c97a94230dfa1c1c4df815e809f0914038815901ae4acc31881510a7208bc0278179081d01fe122807102b2035c959816d362e07ac2de86310a7208bc0bc848700fe51c20f5c07102b2035c0b682450b924b0497a96c102be67a4ced41e98e0216fc2e1853c83bb089c0ee87e503bf02f423d94bc83bb099c13f807102b209142e4801925820ca20ecc8471965075e0eb9449048a0a620ebc245289201c40ac81d709b60ca20ebc245006e08d4038815906c20ca2038c245266e52c437f825f243201c40eac28f2f2101c612281d502b201c40ac824529460754740907709ee417a0ead3370dfe4864a58958b054a0c842de85ae83a31ebcbfa87bb225a13dc75641c7848a09fc03d41c1847606f613f827907ee03fa071d80d01c5065e840906f09e241820b8c65f09d903e610d86990c4605c429f8a1b07f1036e23781dd093d035688c85c12239022604885d4806f0354044829b0416089c07c803701b506363059915201103e657680d5006e15e206dc3252df248ac2f1800f01b503c6b7784a32c290356044822704d20224113858f01aa562c583916f0bf90356044858f044e0a1cb7c80d500e6136414c85fc81ab512495f408981e2512414c80f90112137c1e940898b6603e4a2482990f522aac26f80d5011103e6a248299057a03c696896f929e248ac57680f90a720044006818d032e022401b9449149e4afc1e180f100f6615a0cbc5b3031b5be4081c25f063103e6a788aed03e5007634b9551003903c6107822703be4ff4b7c40d5874a4acc466815a8113089c0ef877f01aa02240fb85b3289201ec0ca92b3257e136c2d7807d00a616f403f822f2d0a12a4203930733b609540c6409d832e44748a181bd1d59022624b80d50efe089c04e8e8120ee081c04494f11ed9027624b85b3044e0354038877f03be51240ca83a509b64acc2d7815b0b7a667ca078541013a17d206ac77f044e2bb4a2484df057902be2fa80890a1a02762828452811341dc0de905080e317e428684f920b9019e841907b0a1a3a1202dc1af03d500fe2be922a806f512414c402184ce14c41b84003854a099c04e8003015e008405d803709861bf426f902a806f16cc17740218042000c01b82a504ce027402d803f017605447958083091a33347008b4d3046392202dc2a504ce016c3478235048e02bc152805b0d2e00fc3478267013a15542d58213043e02ec95982e307320a7a02dc21301760a941339860807f02ec13382a50b7a15641099826806f008400180bb04ce0af2010c003003602ec3bc875f2096000c05d801b0ef21d7c2f083c104ce022410982d705be054489590391ece406481f83ad0ba63802001c021000600dc030876f070100de01b803f20a2099c010800309a20a9402d928100ce18da02dd28104ce0a94010800309a200dc03880350c6e18e48b290bb112668ec10990e523220e8415c8684807f099c1528021000600dc03084d100e218240fb803f00b6148431b9a3b20b6417483080d520c9019e39b93d880b701841c0403f84ce0084001823b108600dc152822d04d64a0410c4021806e099c03980a504d5000e01b803504ce07dc00180b10086008401f8f911f1e3e4c94085011f2900fe3048de3207a0a24820402184ce00d40018043045602c40a88045006e18240fb80210c0e18d4940803f00b6019c0788715159e22dc4a690770ba6196a078c37505120b1c97c88b725ae4074078903880cf016c828904f11da1ae480b405b9eda3dac2808f64807f00fc7ba8f790a023dda01fd005201a0a248054021808a401c0218f67054a099c04e803700e202c4020804302a2008492f904b0e5e0bd480c905d1dfa0ae42e98acf180e2c1445c80e7122612d2010c0350162099c0104003854a099c04e80c10a3614c4001905f006e412c0fb860904ce084c82e82891f0d000e01b82a504ce027406085310a3601c401a81f7045600fca5a805b00ce000c81f4067854a099c04e80c10a3652ec34782430c7a00d41159549079e52041e5802d047a0c4202dc05b231a1cac8df405b8e421c7c8c840038c12406402d918d23663fe48df80670756174428181c71296000c94184b280b71d3416080f91fee016c48b403f854a099c04e80c10a62146c01a860903ee040c01f909b217e430485a81c11f9100fe1528267013a030428d803503a240fc1338577006e146c03881f7020600fa0e8c267054a0274060851b0a62417a01fc63d0c1220b4163872306aa03e48c591b703a200fcdac87bb2372500c8da41d1add63fda081c2670a3618f440d954880e30a94133809d04be0bbc2de9b01360615641b780c0806f0a94133809d006e0bbcd80946a806f52bc1528267013a040c8038037054a099c04e8103006a40fa01bc4fb054a099c04e810320be00dc27d82a504ce02740818047006a18240fb8723058e01c4bc496890456149428184d1129e63cc4bf81d10e9a1dca038c2c7054a099c04e8103042652ec268852528d605440388fb5291a406201bc4fb054a099c04e8103008e07dc8d981d51f46084ca5d8ff709a21494a3594b1243e01c478c91b9006e43b20eac2a504ce027408184fb2366011c01a81772f12149403091ab0f9246d20e8d0ef1efa426c97c92cf0a0500ee01d9b5881f303e428141c1922e) (q (ReplayFast.packedGroup 6 0x447427394132259017e01887ad00aa00ac2a99413009d0156015836d0bc20a7414c877f05ba0b5c02a875f016a16a433d90090c1244248688001227900c61298279206600c405c853300561eb402f91530f9244f202fc4970d0a009c1f8805f048e0b3202fc02b082e164a018c253092e40cc1308279005605940b1803100be021c0d6804904de072c2cf830701ea069c800857b025e0aec0dc8fcb1fb651643df8fde810f00c41298095082e021c813409580be00ac0b28163019e094c24b826105fe6bac0f7816b24f9017e01882532066017c0158ea90f96091c75b405f882e021c75140319cea094c1308279005600c40ce805f0056058c0d683072c020a4c079827c80bf00c4129849700563d84102902705b60e02018c2b72066400439480310056058c130814106920694815805f012a21c494192cd260a1e7c25883810a4e40a2057c253092d01f6057807d1d0613cc83740af815e418203ec0af1d0601f483084f9210101f674180af00fa418427b9078815f02bc0668e830a0a4202057d0532b160a94a41825f0b7a1a6432784c1001e00349e740a984fe099c526409d8a524e6204cc073008e038a042c29b0381019e0428067012f0a742f080bc810b00ac0e0856680cf00ac01b806704ce0222033c02b038200dc33d82a50ace06842ea818500e6540ca089930809f00ac2304037806e019c583804f0056068c01b8067160e013c015823280ff6a3470e404f809e509c01b407180560c62033c037009e4e6401582ee806f00ac027816500ce00dc038866d005641aa038c02b052d019e12f94b0809f013c01585c70476051401b4053805608ea027c02b0cf202a201bc02b045a0a94048402b8056097c027824500ce00dc263809700a603849d9950300060a9414385bd27526c0c03f8472806f019c015825f048a00dca1380472ce6071c26087010dfa075c190808527ba04a42d08235103e056412280470982055c270801701b253a40614037848a01c42bc824501320a7401b4099848a1d8414c4037848a019c038803702ae013c1a3809905ba0c8c1c94099815e019a038c24500e202641828245013a021204cc24528920a64122807b00e301c40158321009e0914819944925ba4f1438087310e7a04cc2d08475038e207c3d48a151dbe00f420b81be80e30b340af8793048a0c140c4818e80cf0914033804f02b601c421b807d0131027614781a08133013c0ad807100ce05e2038c02b009e091404b80e10e0e6a4404e40678132091403886fd0e6a1cec04b8067044e0212038c099009e056c0158245101613040078011001a040404e81592b160644038829882036a449e796150e0e07441138299010b0404042816c83a366dc9108066832314e404c802b04be09140e381ed049208d401b806780ce074430e415984be075204cc04f02b600ac1228099353e05643bf945903224b440ee92dd06464b4412f81290d32178c30a861c83bb6a7c015825f09764f74d9e812927a5064604c8245055a0566122829d0132013c0ad824502b20d0417292d102f1056604c804f02b609149ee817925a21304d02800d02b23e220bcc245065100ae122802b053a05e4a248245053200aa0bcc02b02f206440ebc227048a40ac197902e832340cc81d81898f7a40d20bcc04f2502523c0ad4101810a453a015d031048a00ac25e81790f2600dca2492dd0202025c2a5417982f240cc12287c7031202642a54189848a089c04c838482f309140bc80850f76089c89085012fe905e6122816d044e062430d81912fe905b68ad87c122ad04ce39e86f90f5104063e091572df2448428284eb1d62137c8984085a11e1ef43e3915080f72b641a7402b809e04a401586fd00f620fc21282450abe10b4d7787a9320901ee1228227006e025c14c97f500f6125c2c28e410f360214132402b8056089c080402b80560794080c099020100ae12293dd005604b400b84e30b42006423a81290e02013c0b6810102b660742178429026618842e4416da7a2508a015c245282205b414e8329048a0a749ee94110202089c015816d02f202d411281bf869e0b3405982850bee687439e900c82f3055c122829d27ba50440808227005616940f2804f02da11d409486ff0cf6691c978862106a61a64c1b854d01b20d0c16793d50b6e0b34a1a97ef05090406080816d8252091425f800f001a138ca08816d0d320794042416d848a12fc00887010b92021431085a4810b09149cc808482bf091414e4101848a0a740804099809e091404c415984920b941759a0d255d025e0278245012d040612282bc815f055cc01409d854a097c96a407f8e0e1bf4b7b89bf255501f6147807e80e3013c0ad875d0ebe0914b7b80bd02023e244218227281a098a027c245009e0a3c0388159054a01f48b7843680fb013c147807102b2091404e404f80e20564122804f03ca10dc066809c809f013c97f807d0a2e02ba0a8d03b052a40ca057c04f24321c1c0ac8071048a0a64194407da4321c1c0ac8071048a01f414c80d680fb06fc90c87070dfe05640698071048a4f3c26d807d2c424994057404f809e01c40ac824505321d7c21b807f844e0682027c1d70d3201c40ac8245009e125c03f82270652137430f84db25821c2400c85c90bde10fa03fc07102b209140578234809f075c34c807102b2) (ReplayFast.packedGroup 6 0x9fc9d980a880f74c54129807a80e301c4001c2670006122c2639b0680e302ec05184030482028c05d858700e208ec15e967302a1028e0388953014602ec094823504be4e64064816707b60af2064c0bd2822452a038c0bb0ad602ec13f809700e202a405e40718176025c13f80712e464c540d34071817601c404b828f04fe1f3c054c1a727ba4c52038c0bb0a3e01c404b85d480e309fc04e40098012038a02fc0350efe185a01ac05f019a0612007c0a901c10026007840100121082007c00f006a0dac11189c280a3421483284f902ad00d61be838b001e094c2c781090b2a003c12985b280430144c5b873300c61fea007c03500120084038800f273a091c00982a907aa123c1b8838b018e4d64b91825f00564db4084840b05b20034c2880cb1d1e0322038c2470012008406b80c7080211ac184842108520bb2028c70130f100861ea8009001e5c8c123951327b1003e20080e28013014400482670242083c268400980a2099c004825f00c60bbc2de85190a4603ac31f87e107190026133800900560dc2004c01300a20084071840708161004004800f057e34d415280e50d0a01c4154846b06125ff41eb93dc80e30e2c99f857b00e10396028802101c6101c20584010012003c19c96bf01ca043c1c5933f061a0b2472c40098ec20024159994d062d003e02880e30816101c007838b29ca091c1338149047606640848523363503960cd83d7061101c60728f2080a3014401ac0e3081600d2028c10504ce0144b60871300e20daa028c11b02be00ac0288407164e091c1c583210229057e08d8051080e102c082946f0802099c152848509a21eb42d6815f350e06920afc267051a5afc01b80d102c6135c1be813e82370144203840b020a51bc800814104ce07dc73a902f206221d4286902b031e143c8164105820a0144200815f062e102c203811b2a8e40da0afc0510802102c203811b0d0a0144200840b04ce035c303999e820b099c0af4051a73a0414133822f0462004c0b481b100a2057e06b863507a90416133825f091d01c60288247002626ea031c27f033e0864c85810700c6101c19e9225054e0294038946b02be04140de99e902f106f62038449338a05e674f89ee80e3086413f8063080e0a9c9128449033e041cc85825f058a0cd403899c506b627ba038c06304fe134412f81bd066a67a417083d480c709fc12f807100c605e2083c539049608aa031c19f043209fc12f82a509160f8419a85bd020a51f4d2287f9096e143c014863f00c6041a0bcc21f02f22d1c12f827f025208d44218b3b090608a644b88fe843f09fc12f8129045a0864c85819f07be4894052946b0a62087a0bcc27f04be04a411682193216067c0bc83fd0451087e817821f1ec105e613f825f025208b410c990b033e05e4114d225014a51ac298902f1ec2409c10fd0310cc240a20bcc2193216097c13f8129046a254c0cf834b06ce0f7c10f9039105a05e4bf9881f2892641210fc25f025208d442185cb043e3854c558c50843f120c21d88ff1136483c2b2962f1bee2a64403880908b21abcbe7958d0e4a1e543fa421984fe00dc2d9821584be09fc18c415d82ba00da109c3bf286d083e01b85b2840b03d4015822702924ed4d609699073625ccc9582e883fb00ac2d941f595926a1c7b8417d82fa010c85e99ff084507b633d803683d700c433d41e9805607020eed43904f2503a0ebc10b33b64b7a0acc02b039610ac0ac41d5869a109c20a99b283a30fbc70a41c9ae824b4ca0b41c7893a094c2e280d107b2096c0dfc57d2c6d06f612f819f0fed069e814903109d640aa0a5cc2d191a2c746cb814b1b3d008e011903880770ebc01d41a585862c22072c0e515f5068e6818c771a2a302c6878b09087227da0c9c28d0a6e01440e44159b5624ffa070c15901c1017e02f84ec8153094c13380a922de06120c8c0f502ca058417a832d0156049c21283ba831f06242c485a3169506265a385971c7d05e62df87e10a9105660ac84f30a16417a070d05b0a2241b2011c0231f61021e04387cd0f96453a043c0e1010d036e23780db04b905c67da8fbb09e23eda0b6c02b02d761540b2415f84be064c49b415b820219ea0a2cb9b2859047e39b811e820309e40a2822704fe040406284970b1e39f43bf808f0b4e41b20a2c1450379056674084f11cf5055e74587c71d01051608082790b650356015902d2056139c814404f80560354027410180560a1c13c8091020104ce015816302c201cc5be410184f21dfc01585d504f200ac13f857d0202097c04285e309821bfc90c869880bf017c34440d581aa139c27e912c820300aca23408580560212079c02b0afa130a071c247018d000613f8253005615f4ac9921f0e8608841d0800080bf13fc2738e7a80ab00ac0e58238800300c4000802b00aa154c0b194cb00be0c92070c02b0f8e44da06cc02b0acd025601584032be5017e01580310acd0156018800100560a7414c875f0c1e05c2000c0310056015402f809501b20db42f082990efe0b7416b91772116200405a900921ee474433d86090001036601580d8812b017c02a80310056025406cc2772826154a04ac05f00aa00c414c875f0ced021e015913880bf00ac27d855300620154a09819680ab00ac02a84fb07010156018802b0f5a01542a9805f0f92)))) (q (q (ReplayFast.packedGroup 6 0xdc00582a5010a07b2016c77f005617b4a06400fa076014c030802d005e021c015800f03d20ccca09804e805f027c055800b005e00ac18f829d09264422016c061001640ec017802b0efe021c09b805302020ccc005806109aa00d41528055306e00ac3bf85d5275a1ea40338073005a1c3450a93ec80c300ac030903b0f9a40b2033c00b082e104c232849108961ea2030c0530a6640c202fc009092d017609487ce80a301b41bb404db58200040be8227050e0a9423b85610c56119c19240498a5a005a017c843005607041ef802f092e210c06383e50252015401d978d009a01240ec404d825207b40159699021a274423f94bd0dfe1e14c3880db04761fec0f580ad02d9012634081b90d86271c223845706062014213403b908e3142017c843005600bc2748566805f210c015823b108600bcb4c8843092e4bc41ef80c7054a01542f383e900fe31446f38bc11c4615b4659402f84c218a44218097009d005e0d380010cf617c400b884303d2254c024802f133207640dc804d0d4e00ea026c7c71f7501260008017108603fa017c0010cf6210c0f48953051e26640ec81b9005e01f439d92dd0f46061cc3880bc805f59cc3538fbc802f07f400b81a7005e17b49158380802f00040fe81a701c2011c05f8017000219ec12f85e30b1e130483a86ff053653fa022c3412cf9010e12480da806b00bc01b80c4805b01cc022802c805f00040ad402d8186002c060402386b21c2a010c0230042210c017802d168e08ec06383b7010e0e2c3d4402d80460e2c3d481410042210c0168109061a2842017c0230012125c010802f006a2d1c2c7808f1d5100d60178021108607042b38034805f008c0048021108600bc5a384a5038209841c583090f5211240f5402f804240b401787c50f9640cc2ed9034805f05040118009092e0084017988b011606240108843001e44dc3e391390f5256ac96e8301227a1c6c39d873d031a446445c8913096100be046988a8043008c1c58021005b004c011c8471c29008601581091df200ac186401b86f640e2007c00f003601dc8aa401b8f8a1f348a8400fa26e44ec3e09140801700042e2802b02c600dc24e800b051a0f4c958800f02b203442688009295e674c00d8021004638642a8929310aa0474322402380020024015801b0b8a002c1e9800f295e00dc24e828d287205742079655012a154a010c0090056000400d85c500160f4c00794af006e127495880d102c60a3403c802902ba024c0e69aa28037000401b849d0b8a00ac0b1800b051a0f4c958800f02b2034408599d3295e50e42c0400f80560852005c0010056040c00780010056171401b800b035e1274024816334c66ad2007c001006e127400581af009200ac2e283b101a208ec0b1815d00123cac030852f03260134085881b105a01e409f81c3081d002e00085c5005600dc068816302ba127400493a7012601d40058379066a01840ed81cf04e20134c9d869b0e1a103c2be819d0f5a0adc00797110d7a3bb486491d9235244147d5805d0e5e00ba007c7ad000200ac11d884302ba0f7c01b849d01ba003ccce835d0135003e000802b0476210c0ae83df006e127406e800f06ba04d4844400f8002333409791d92352174c7d5400b80160084000815d001e0ff41a5800b006e12742e2802b02c64e9c18c81c7057e42e41879537356a1cdcb40400f801600042e2802b02c601d40ae803701a2002420781cd005215f42c1400b8056000401b849d0b8a058cd319af88003006c129827f04ce008c000800b053a1784cc796f721710006129800f044e000401a40238036094c007829b08e215840008227342a0382007c01b043a0004129827f005a010c3a182eb001e006c449834d04e9003e13f825300861d0c016800f0012099c01589530046006c10e800105ce0b2c059906903663452021c02d004600041298328805b003c14782530341003e1298097001d008e00d82533429006e0058253019a1dfc00d85e1000209fc011802b01e600d2005c25304ce003c113852d001e089c000825304fe0ca4b7c807d001600b401dc82100a100b6113873f0ff64a1c0ef400b80163a2a007c253001e000610d80008017421c27c90688007168c073889530290006129800104ce2c1c0018227001617542f0802384ce008a005c26704a62c1c0008003044e0894110827f09f64e941998171160e13ec4a981970e8607dc800800b207220b4128858f20e1002e3098f67207e417c01d90648003171411280b7016a1dfc00082670056000c04885788007002c001824934a9000e02f80670086020c001800b014a02ec058851b0a62092c202825312a608343d7800912a6094c07780712296041c0a4818103460f9c1f682c7025220dc2f380ed1f5e129c0c5980b290200b2038c39720fd008e011895280cf017c02185b280bf000c0218953047609fc129809d0b1e019c02f85e10cad019e28f823a80bf08ec12985d48087000c01585c5016e02d4112877f00020222005c00b016e019a005c07b04be0024038800b0006254c0a4805f047608ac02180a30d464ecc8a58763264a52f441b878d103e3b0ccc0833e814701c49da807b0d1a04ec0a4808308be600c0a5405f84be094c0f2809d00bd01ee0388003025208d41558239278609fc05188390f9e4dc4b91807a8147) (q (ReplayFast.packedGroup 6 0x3473a85330056003c1a082f68037005c0068e750a6640c40188279066640a4015902d117e2314941891d0072019401f400b802e003473a80ad00c200ac018800b0536082c07880f88017004400c800b03de0e9c815800f0656005c817801d204e0f0c1e39013003601ac3ac824d0541007600880190016003473a94df1ec2082424b400f803200c400880170016007c05c800f005a00742998521092e40d4813902f00520824a6f8f60805300dc00c800b204e40bc8158fb10ade080c3068bd0801f00a4123800d001e39d2016d449278900a60148d15006e162468740298062002c0158029082a105c00f802d2d0a079ccbe402d802e007c050859d0a6609e400c80310022002c983932733e21bf438399630f560e8c2cd802c805300640188017005604a41589449057e072200fc00d1ce90066015801704c20a9427a82ef006200440058019003e058c020859b00b5007e01880170056098426880b9003e0984398852127b218fa00fc019003b00c4a2493c5003d0066018802b002e55443d4800b092e098415284f505de0df400c804101720da401480590bb61cf412a801d028500a600b803104c2006402080b92892028401587a9015a13240f097e11b7d00660158017085600c43d4837d0016125c2748261290a20b400c805b1eae02e401a98ef0829006600b802b04c20bbc01887a900160a9427a8255035900360188011002e002c015808302c60594021804500521cc400682a504c20bbc27a805b12561b442cd400d806200a4015808302c6011c00680190086698c01b873102ca5bbc00b800b0282125c025827903ba40a4019804f02521e8c38787070b921dec34c82b703964c8c0d581f8809f00a4015808302c600c4023812d160240d2025c031005200ac0418163008e0034d31873109961142023c02b0106058c0088165019e04fc018804500521cc4023870f0e0e1152023c02900621cc43d14029808a010c015808302ca058c06780310022005c005804b051a0f4c958807928721cec2778029027e125c1be8a5f2536011c0c1869f0819012e015808302c600440b280cf00620774028813f002e098419281472536048a023c46d2f150116015808302ca00c400b8045008e09840ee8080808f00ac0b28017051a0f4c95892930e7613ba022c0430062002c3b08497008a522c0c140458016125c01887310056020c0b28163019e00440228043002e05040ee851d116a59bc01b902903a60adc01993231f6a07fc81f40438056020c0b28163019e00c40088017001649f4020826103ba07bc02183eb25260a8ca1d8324808700c4041802b02ca01040ee801704c2058c067801124fa4e9c02181470bb60c92021c011001607bc2368ac7068a499c214812503ad0106015816302ca033c008927d274e010417781f32872024c36783d2808300ac0b1801100ea005c0058ac7005e58da01ac09327aa5212018c02b002e40b48198041206200c405c852b0a4240a42ab80351e5e054c3df9035023e4c4201ad02b005640b42b88e3e806300c4817802b02c6059473a80350402081c9d38f60808340cc0158372806300ac0188380807f3be40a98f2e806300dc01883bd206500c600b85331cea005c2998031006e149c81990290056058c0b280cf002201140a087270226404cb2f8737056e4c42018c0170a4e40cc01b85572051007e01582f6803b00ac2ba8093260d00460158011048e0f541b89ac108fe53f4c384011802200ac00e820b001e059400f804301fa1ea40158011003a082c0078165003e010c0258163276a4e9c00b800b006200fcc2a83fb078e075201fc01d002e007c00884430056082c0078163008615f4130996327fe0c94d1d834c803f00ac008801d0416003c0b18165276a095c0958127002e0984005804113a218140f8816f003e00c42728a32803f5154a0a401da76a007400589d1002e110c015942d024e007c05c80ad0676105438c84d316c214d4262836927ba294200fd42d005605949d3802b02ca00fc26995570f52002c24b84cf1dad007600b802b13c6010cb1c80ad037d004601582c5002e004400e80308023011c0088043003e00ac00b842b248a15343c58bea808f00ac00b842b0886002c0238569276a50b40a281f1024e286cd4883c7102a3d6437f87fb02d5011e015801708560b144e884430492002c2b493b502224ca424c81f0803b00ac00b842b088603c400e81108083092400b802b03960bcc0c880f501f602e40b1812b14360ea484a8195006100fe0158451002e110c2be9ab4806f00ac81640358016125a017c73b099500b600b8279001600ac0b1802d003e60dc0b080f701a6018414d820b01721a64ae985c90e021c3c3f194db0f4e00c47798840805b00ac0b081630082042c00b8f5904f202e4016968501e24eb418a831d005e005c0158163048e0182017c0170056058c030829b041614cc05c800b14321a640b9839d027100b60158163002e14cc2a94017805e00b400b809f005650444c082f6802f005c0158185005e00aca498162805f005c06a402d8efe00b4007802b002e002c2bc813329960bda016c02b030a005e01a8037005a00bc01580d9002e097c2f1869902c66a7c2a94035805600fa00bc03701b2178c143825f005a00bc00780470132091c26080170dfe1a64d48942c805f) (ReplayFast.packedGroup 6 0x5dbc474803d092e03b4059817b0005001600480f50002210c1d98445004a00b49da839b2d320014a16992b001a0f4400782f5089a4e84c32400f8ad2001401280450409003600485690002210c08693b5076600b4003860903e2085c29d4009802600240ec80008013001c00780130c1200044218009012e0122004c007001200040168497008222a443281b9001e004c361884304f20f9430c8805069a0052004c0130099001e01b800d0002004c51b80090002210c0158321000e125a006c0370002210c978804b0076003400ac00103b200b44cc85e7009a00a4453920f036e002c0108043005e005c00a80b30066191c6a2404d8b320002019c0010042002c0168999036e211c70e8043155e03740198d8480970004010804b0f36111c00c8e1c8097211c00040238002211c70e8e1515ea3512006c00d0765003e00088430791001e00780068033008ca82804a801f006400740038006003a005c00b031d012e178800e808f10f4007404580164f92021c14d001d0106c69800e807f0c2c00740378016254a01ac9f7001d00c6bdf800e805f608c0074029b0b2003a013d813001d008eb17800e803f04a424a401d822e003a00dc119001d005e074800e802b023400740119316003a003c7ad001206b461c8db1004e1abc0144001801e00040088e1500260e2c1da40018016003c00884790002001c00a8e3f34e2330c002942d06c6141c3d48d51021e005c3ce936b208a1ebcc3e4015801e00040178496800f003c000802f092e003c000802f08f200446fb83e91c7e69c4661800507361ea46a88411248100060088c610016003c00f801d0b2e006ca16810f08760044357951f01be03740118a99061a125c6fb93b508ee3cac22c81b512a612040fd982f11fe240c3c987950fda226c4419811029e05dc0418007000200c4b668dcd10be005486d40319bee11e4687840f19f2592c91c8d968047003c00e8597003650b4087801f0022002c00786af321a547c06e830d1bee373422c83e9359a07ecc17886911fe1e4c3f6808d113600dc687401f801e006c23c80112ede008c35796d1003e05dcc0882591136228c6cb88ff1356191c24b803d095e120a011c01118c1007e007801b003a165ca16810f00221abca8f80dd0046643400f814f10d222041ef83f3241e59ec91387930fda0ed46e680311a1d008ebb78496803f003c3578011011a64341da8dcd0626343a00ec0111c7d006e0088e3f001e0044d388cc2802b202437d4011801e005424b802f00210056007801b006a004c00f801d00de005401180dd0c4a6dbc0078e1d196616ecafd9858803b003c00e800f13063564d388c7e803f003c00d8013006a118c1cd801f0876260c69895d907de65a201ac00b001e063c355879b006a367caf88d5900de03744d18005199500d600796e90836348c03780dd0b72004c6c2401b801e00460d48011001e106cade8c2c8023003c00880e702aa06a2008c00f0352150c355879b00220e2c62881fb34e2209c22c8bfb003600f4622401180161ea4084830d1e05003e0058b4b001600440078039006a004c004849715de2be45a6856d16610046005800f0072004c1238009002100e6094824704be129c0fe8330806b04a40058035125e2494007856906ca0d7c123849507aa1d8c009846b168e16ec06e830d0896558427295ef278a6134c808431078e0c9c1c398ae806b04a4005800f048e12541af9a9f021e1ebc0098009168e69a43608953064200ac3d6849b03e900ae1239442801f002c59d800b168e04f44cf86ab001e125c01580350016018c5a38f2b169e2d346d68b4a806b002c007849700562d1c09e89ab120e211cbb78b3126422c9a015c00b001e125c23c855500162bbc0058af9108e002c5a3822913bd003e005843b108e2d1c09e89ab120e003cbea96cf2a662be45988b09163a1284015400f8016003c5a6800b168e04f44d58907108e1e6c01c97972d9e47b401a8b08807300e4a94803e8073002c593800b168e04f44d491f5108e1e6c1f7868300162bbc00589ab120e11e40028039285a15a458a845b1f36084406e8130801f002c5a3800f3042228c4d5813c801f003c01fc00b15dd003e0058847007e107422e800f07362c9c2a29538807f002c52b8b468073002c002839b162a1514a4a400d8016003201bda492d9900d600584792f2e59ecd1b80dd135605ec4838b272a6649c41084033a4e20052018c27b038900060008230805f0024234402d80160d2c00480a6805700f458a40299ee20e0c34e401f88c6007670e96e91a89006ed618c0b087604f44d589072d9e125cbb785ff315a3112001c08d0005006600c801b00ae1abca9d88a31356227c4938441105200841788e48803731b400cc7f302fe0d9c3d6800935e1005e0e88dcc802327140d68174801f002c57c400d84c20132005c019001a005c0158e750142002c290943105ed002e00b800d1cea02e4018800b057e40c2005c00b002e003473a80ad005600c43b7802f0a69002e815800b1f6201a40068e75005640b400c80310022005c13c80af066614cc8149031001e0e9c0dd8213274615c401f400fa056006c00b800d1cea14cc818874b00c209e40058fb100d200ac816800f065600c41509013003a3cbc03282f7123620b49d6895720724ec481b401d802e))) (q (ReplayFast.packedGroup 3 0x2c008838b1ab1002600386090006017c002800110860024634844707aa003444c889f240a233cb4e99472ac60e7c20f8d9f021e008401f8d592a620f1498d400d800a31a40138e3e8013001c001805f0d86000400e80411156219c0049a69004100262d88003800a0004421803b009a000c0ec8021001200d401887af00ba1632004c001000a111c01d40038002001401d80230002008442184e52d32001401d80070c12013400196ff30e223a407680470882006c38e80188007001c000884309ca0434b4c876308ee1824001881f0fce10c4219804d0002001401d80210f360062001c0010042210c27280050076) (q (ReplayFast.packedGroup 1 0x7c3d783d5100a0084003800b0d82017c002835f06ca00e408781b534d224bc498889b10ca18640138c6c801700240018005199631a41af86af021e) (ReplayFast.packedGroup 0 0x3000200840058009000a2fec0f184470031000e00088430006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38332 : (runProg 6 (evenMask 217) (s38332,get4 s38332 0) p38332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s38332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2996 u124 124),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u1 Z3 1)⟩,⟨Z574,(R Z4160 u103 103),Z574,Z574⟩,⟨Z1445,Z5075,Z1445,Z1445⟩,⟨Z2185,(R (R Z5690 u60 60) u124 124),Z2185,Z2185⟩⟩,⟨⟨Z139,Z3393,(R (R Z7474 u16 16) u80 80),Z139⟩,⟨Z923,(R (R Z4544 u60 60) u124 124),Z923,Z923⟩,⟨(R (R Z1630 u16 16) u24 24),Z5222,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 Z2297 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z290,Z3616,Z7618,Z290⟩,⟨Z1095,(R Z4790 u102 102),Z1095,Z1095⟩,⟨Z1832,Z5368,Z1832,Z1832⟩,⟨(R u113 Z2508 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z476,Z3800,Z7716,Z476⟩,⟨Z1329,Z4940,Z1329,Z1329⟩,⟨Z2002,Z5536,Z2002,Z2002⟩,⟨(R (R Z2680 u120 120) u124 124),Z7224,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z3169 62),(R (R Z7418 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z606,(R Z4224 u103 103),Z606,Z606⟩,⟨(R u29 Z1477 29),Z5104,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2218,Z5733,Z2218,Z2218⟩⟩,⟨⟨Z174,Z3456,Z7498,Z174⟩,⟨Z962,(R Z4623 u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5249 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6815,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z318,Z3665,(R (R Z7648 u24 24) u88 88),Z318⟩,⟨(R Z1143 u88 88),(R Z4829 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,Z5425,Z1854,Z1854⟩,⟨(R u49 Z2525 49),Z7028,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z502,Z3874,Z7748,Z502⟩,⟨Z1357,Z4973,Z1357,Z1357⟩,⟨Z2045,Z5566,Z2045,Z2045⟩,⟨(R u62 Z2754 62),Z7257,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7437 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z4358 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5132,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2241,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2241,Z2241⟩⟩,⟨⟨Z190,Z3501,Z7533,Z190⟩,⟨Z998,(R (R Z4697 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1761 u102 102),(R Z5280 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u45 Z2393 45),Z6834,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z353,Z3716,(R (R Z7666 u24 24) u88 88),Z353⟩,⟨Z1193,Z4863,Z1193,Z1193⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z531,Z4024,Z7786,Z531⟩,⟨Z1391,(R (R Z5009 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2116 109),Z5612,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2845 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R (R Z7456 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z776 u77 77),(R (R Z4459 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1565 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2268 u60 60),(R (R Z6752 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z255,Z3566,Z7582,Z255⟩,⟨(R Z1036 u88 88),Z4755,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,Z5328,Z1815,Z1815⟩,⟨Z2466,Z6863,Z2466,Z2466⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3758,(R (R Z7686 u24 24) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z4913 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1945,Z5509,Z1945,Z1945⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z554,Z4094,Z554,Z554⟩,⟨Z1414,(R (R Z5048 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2161,(R Z5655 u103 103),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3019,(R (R Z7403 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z581,(R (R Z4177 u60 60) u124 124),Z581,Z581⟩,⟨Z1453,Z5083,Z1453,Z1453⟩,⟨Z2189,Z5712,Z2189,Z2189⟩⟩,⟨⟨Z148,Z3412,(R (R Z7480 u16 16) u80 80),Z148⟩,⟨Z929,(R (R Z4579 u60 60) u124 124),Z929,Z929⟩,⟨Z1645,Z5229,Z1645,Z1645⟩,⟨(R u45 Z2306 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z297 u102 102),Z3620,(R (R Z7635 u24 24) u88 88),(R Z297 u102 102)⟩,⟨(R Z1118 u24 24),(R (R Z4796 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1836,Z5377,Z1836,Z1836⟩,⟨(R u113 Z2512 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z486,Z3829,Z7733,Z486⟩,⟨Z1336,Z4954,Z1336,Z1336⟩,⟨(R u56 Z2033 56),Z5544,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2714 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 (R Z3182 u61 61) 62),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u65 Z34 65)⟩,⟨(R Z613 u80 80),(R (R Z4242 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),Z5109,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,(R (R Z5744 u60 60) u124 124),Z2223,Z2223⟩⟩,⟨⟨Z178,Z3463,(R (R Z7505 u24 24) u88 88),Z178⟩,⟨Z970,(R (R (R Z4637 u60 60) u103 103) u124 124),Z970,Z970⟩,⟨Z1712,(R Z5259 u102 102),Z1712,Z1712⟩,⟨(R u45 Z2336 45),(R (R Z6821 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z329,Z3677,(R (R Z7652 u24 24) u88 88),Z329⟩,⟨(R Z1147 u88 88),Z4838,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,(R Z5434 u102 102),Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z506,Z3878,Z7760,Z506⟩,⟨Z1362,Z4981,Z1362,Z1362⟩,⟨(R u56 Z2049 56),Z5587,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7275,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 Z3280 62),(R (R Z7443 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z722 u77 77),(R Z4392 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1527 93),(R Z5140 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2246,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2246,Z2246⟩⟩,⟨⟨Z194,Z3524,Z7558,Z194⟩,⟨Z1005,Z4733,Z1005,Z1005⟩,⟨Z1770,(R Z5287 u103 103),Z1770,Z1770⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6842,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z366,Z3725,(R (R Z7670 u24 24) u88 88),Z366⟩,⟨(R Z1198 u88 88),(R Z4876 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1894,(R (R Z5473 u102 102) u103 103),Z1894,Z1894⟩,⟨(R u49 Z2577 49),(R (R Z7113 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z537,(R (R Z4039 u60 60) u124 124),Z7800,Z537⟩,⟨Z1400,(R Z5022 u102 102),Z1400,Z1400⟩,⟨Z2133,(R Z5619 u102 102),Z2133,Z2133⟩,⟨(R u56 Z2852 56),Z7311,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3337,(R (R Z7460 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2273,Z6761,Z2273,Z2273⟩⟩,⟨⟨Z263,Z3575,Z7591,Z263⟩,⟨(R Z1040 u88 88),(R Z4759 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1820,Z5340,Z1820,Z1820⟩,⟨Z2473,Z6871,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7691,(R u65 Z434 65)⟩,⟨Z1309,Z4922,Z1309,Z1309⟩,⟨Z1949,Z5516,Z1949,Z1949⟩,⟨(R u113 Z2615 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,⟨Z1419,Z5060,Z1419,Z1419⟩,⟨Z2170,(R Z5664 u103 103),Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z7346,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3025 u63 63),(R (R Z7410 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z591 u16 16),Z4194,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1462 u124 124),Z5090,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2204,(R Z5719 u102 102),Z2204,Z2204⟩⟩,⟨⟨Z162,Z3427,(R (R Z7486 u16 16) u80 80),Z162⟩,⟨Z933,(R Z4595 u102 102),Z933,Z933⟩,⟨(R (R Z1656 u80 80) u88 88),Z5237,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2315 109),Z6795,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z302,Z3637,(R (R Z7639 u24 24) u88 88),Z302⟩,⟨Z1127,Z4802,Z1127,Z1127⟩,⟨Z1846,(R Z5391 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z492,Z3852,Z7738,Z492⟩,⟨Z1347,Z4959,Z1347,Z1347⟩,⟨Z2037,(R Z5552 u102 102),Z2037,Z2037⟩,⟨(R Z2731 u125 125),Z7239,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3245 127),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R Z617 u80 80),(R (R Z4304 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5117,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2230,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2230,Z2230⟩⟩,⟨⟨Z182,Z3488,(R (R Z7509 u24 24) u88 88),Z182⟩,⟨Z985,Z4656,Z985,Z985⟩,⟨Z1735,Z5263,Z1735,Z1735⟩,⟨(R u109 Z2356 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3683,(R (R Z7656 u24 24) u88 88),Z340⟩,⟨(R Z1169 u24 24),(R (R Z4846 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1863,(R (R Z5440 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z510,Z3976,Z7775,Z510⟩,⟨Z1380,(R Z4993 u102 102),Z1380,Z1380⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5595 u60 60) u124 124),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u56 Z2790 56),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R (R Z7447 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4426,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2253,(R (R Z5840 u60 60) u124 124),Z2253,Z2253⟩⟩,⟨⟨(R u65 Z226 65),Z3534,(R (R Z7570 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1019,Z4739,Z1019,Z1019⟩,⟨Z1789,(R (R Z5300 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6850,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3732,(R (R Z7674 u24 24) u88 88),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z4895 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1928,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1928,Z1928⟩,⟨(R u49 Z2587 49),Z7129,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z543,Z4064,Z7809,Z543⟩,⟨Z1406,(R Z5030 u103 103),Z1406,Z1406⟩,⟨Z2150,(R Z5626 u103 103),Z2150,Z2150⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7324,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R (R Z7464 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5184 u60 60) u124 124),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2281,(R (R Z6779 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨Z270,Z3589,Z7601,Z270⟩,⟨Z1065,Z4769,Z1065,Z1065⟩,⟨Z1824,Z5346,Z1824,Z1824⟩,⟨(R Z2483 u80 80),Z6880,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,Z7703,(R u65 Z447 65)⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨Z1984,(R Z5523 u102 102),Z1984,Z1984⟩,⟨(R u56 Z2647 56),(R (R Z7199 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z562,Z4128,Z562,Z562⟩,⟨Z1427,(R Z5064 u102 102),Z1427,Z1427⟩,⟨Z2176,(R (R Z5672 u102 102) u103 103),Z2176,Z2176⟩,⟨(R u62 Z2964 62),Z7354,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3043 127),(R (R Z7414 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z599,Z4210,Z599,Z599⟩,⟨(R u29 Z1468 29),Z5095,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2212,(R Z5726 u103 103),Z2212,Z2212⟩⟩,⟨⟨Z166,Z3451,Z7490,Z166⟩,⟨Z957,(R (R (R Z4609 u60 60) u102 102) u124 124),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6807,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z310,Z3644,(R (R Z7644 u24 24) u88 88),Z310⟩,⟨Z1139,(R Z4817 u102 102),Z1139,Z1139⟩,⟨Z1850,(R (R Z5400 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z7002,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z498,Z3861,Z7743,Z498⟩,⟨Z1353,Z4966,Z1353,Z1353⟩,⟨Z2041,(R Z5559 u103 103),Z2041,Z2041⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7245,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R Z3258 u125 125) 127),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z695 u13 13) u16 16),(R Z4334 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2237,(R (R Z5789 u102 102) u103 103),Z2237,Z2237⟩⟩,⟨⟨Z186,Z3495,Z7517,Z186⟩,⟨Z991,(R (R Z4664 u60 60) u124 124),Z991,Z991⟩,⟨Z1754,(R (R Z5274 u60 60) u124 124),Z1754,Z1754⟩,⟨Z2382,Z6829,Z2382,Z2382⟩⟩,⟨⟨(R Z349 u103 103),Z3707,(R (R Z7662 u24 24) u88 88),(R Z349 u103 103)⟩,⟨(R Z1173 u24 24),Z4854,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5448,Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z519,(R Z4015 u102 102),Z7779,Z519⟩,⟨Z1385,(R Z5004 u103 103),Z1385,Z1385⟩,⟨Z2083,Z5602,Z2083,Z2083⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7300 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R (R Z7452 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4446,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2264,(R (R Z6719 u24 24) u88 88),Z2264,Z2264⟩⟩,⟨⟨(R u65 Z239 65),Z3542,(R (R Z7575 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1029,(R (R Z4748 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1811,Z5317,Z1811,Z1811⟩,⟨(R Z2458 u16 16),Z6857,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z392,Z3738,(R (R Z7679 u24 24) u88 88),Z392⟩,⟨(R u93 Z1281 93),Z4909,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R (R Z7176 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z547,(R Z4087 u102 102),Z7824,Z547⟩,⟨Z1410,Z5037,Z1410,Z1410⟩,⟨Z2156,(R (R Z5635 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2893,(R (R Z7334 u24 24) u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R (R Z7469 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z907,Z4527,Z907,Z907⟩,⟨Z1606,Z5209,Z1606,Z1606⟩,⟨(R Z2291 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z281,Z3596,Z7608,Z281⟩,⟨(R u93 Z1082 93),(R (R Z4781 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,(R Z5354 u102 102),Z1828,Z1828⟩,⟨(R Z2487 u80 80),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z465,Z3793,Z7708,Z465⟩,⟨Z1323,Z4932,Z1323,Z1323⟩,⟨Z1998,(R (R Z5529 u60 60) u124 124),Z1998,Z1998⟩,⟨(R (R Z2675 u120 120) u124 124),Z7209,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z567,Z4151,Z567,Z567⟩,⟨Z1440,Z5068,Z1440,Z1440⟩,⟨Z2181,(R Z5680 u103 103),Z2181,Z2181⟩,⟨Z2992,Z7364,Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2998 u124 124) u126 126),(R (R Z7400 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z575,Z4162,Z575,Z575⟩,⟨Z1447,(R Z5079 u102 102),Z1447,Z1447⟩,⟨Z2186,Z5693,Z2186,Z2186⟩⟩,⟨⟨Z141,Z3395,(R (R Z7475 u16 16) u80 80),Z141⟩,⟨Z924,(R Z4556 u102 102),Z924,Z924⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5226 u102 102),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 Z2299 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z294,Z3617,Z7620,Z294⟩,⟨Z1101,(R Z4791 u103 103),Z1101,Z1101⟩,⟨Z1833,(R (R Z5370 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z478,Z3823,Z7718,Z478⟩,⟨Z1330,Z4941,Z1330,Z1330⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨(R u49 Z2682 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 (R Z3179 u61 61) 62),(R (R Z7420 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z607,Z4227,Z607,Z607⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5106 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2219,(R (R Z5735 u60 60) u124 124),Z2219,Z2219⟩⟩,⟨⟨Z175,Z3458,(R (R Z7501 u24 24) u88 88),Z175⟩,⟨Z967,(R Z4624 u103 103),Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2333 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z320,Z3671,(R (R Z7649 u24 24) u88 88),Z320⟩,⟨(R Z1144 u88 88),(R Z4830 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1856,(R (R Z5428 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z503,Z3875,Z7749,Z503⟩,⟨Z1358,(R (R Z4976 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u56 Z2046 56),(R (R Z5569 u60 60) u124 124),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7258,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,(R (R Z7438 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4359 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z5133,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2242,(R Z5802 u102 102),Z2242,Z2242⟩⟩,⟨⟨Z191,Z3503,Z7546,Z191⟩,⟨Z999,(R (R Z4698 u60 60) u124 124),Z999,Z999⟩,⟨Z1762,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1762,Z1762⟩,⟨(R u45 Z2395 45),Z6839,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z354,Z3718,(R (R Z7667 u24 24) u88 88),Z354⟩,⟨(R Z1195 u88 88),(R (R Z4865 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z1873 45),Z5458,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2558 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z534,Z4028,Z7797,Z534⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨(R u109 Z2121 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2846 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3331,(R (R Z7457 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4460 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5165 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2269,Z6754,Z2269,Z2269⟩⟩,⟨⟨Z259,Z3569,Z7583,Z259⟩,⟨(R Z1037 u88 88),Z4756,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5332 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2467,Z6864,Z2467,Z2467⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3759,(R (R Z7687 u24 24) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z4915,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1946,Z5511,Z1946,Z1946⟩,⟨(R u113 Z2612 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z555,Z4095,Z555,Z555⟩,⟨Z1415,Z5057,Z1415,Z1415⟩,⟨Z2164,Z5657,Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R (R Z7342 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3020 u60 60) u63 63),(R (R Z7404 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z585,(R (R Z4178 u60 60) u124 124),Z585,Z585⟩,⟨Z1456,(R (R Z5085 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2197,(R (R Z5714 u60 60) u124 124),Z2197,Z2197⟩⟩,⟨⟨Z152,Z3413,(R (R Z7481 u16 16) u80 80),Z152⟩,⟨Z930,(R (R Z4580 u60 60) u124 124),Z930,Z930⟩,⟨(R (R Z1653 u80 80) u88 88),Z5230,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6792 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),Z3632,(R (R Z7636 u24 24) u88 88),(R Z298 u102 102)⟩,⟨(R Z1119 u24 24),Z4799,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,(R (R Z5379 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z488,Z3830,Z7734,Z488⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨Z2034,Z5545,Z2034,Z2034⟩,⟨(R u113 Z2719 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R Z3183 u61 61) 62),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z35⟩,⟨(R Z614 u80 80),(R (R Z4243 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z5110,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2224,(R (R Z5753 u102 102) u103 103),Z2224,Z2224⟩⟩,⟨⟨Z179,Z3464,(R (R Z7506 u24 24) u88 88),Z179⟩,⟨Z979,(R (R (R Z4639 u60 60) u103 103) u124 124),Z979,Z979⟩,⟨Z1723,(R Z5260 u103 103),Z1723,Z1723⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6822 u24 24) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z331,Z3679,(R (R Z7653 u24 24) u88 88),Z331⟩,⟨Z1148,(R Z4840 u102 102),Z1148,Z1148⟩,⟨Z1860,Z5436,Z1860,Z1860⟩,⟨(R u49 Z2530 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z507,Z3879,Z7769,Z507⟩,⟨Z1368,Z4986,Z1368,Z1368⟩,⟨(R u56 Z2050 56),(R Z5589 u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7284,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z3284 56),(R (R Z7444 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z724,(R (R Z4410 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1528 93),Z5141,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2247,(R Z5823 u103 103),Z2247,Z2247⟩⟩,⟨⟨(R u1 Z195 1),Z3527,(R (R Z7567 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1009,Z4734,Z1009,Z1009⟩,⟨Z1782,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1782,Z1782⟩,⟨(R u109 Z2412 109),Z6843,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3726,(R (R Z7671 u24 24) u88 88),(R Z375 u16 16)⟩,⟨(R Z1199 u88 88),(R (R (R Z4880 u60 60) u103 103) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5474 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2578 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z539,(R (R Z4040 u60 60) u124 124),Z7802,Z539⟩,⟨Z1401,(R Z5023 u102 102),Z1401,Z1401⟩,⟨Z2136,(R Z5620 u102 102),Z2136,Z2136⟩,⟨(R u56 Z2854 56),(R (R Z7320 u24 24) u88 88),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R (R Z7461 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4502 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5173,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2275,Z6766,Z2275,Z2275⟩⟩,⟨⟨Z264,Z3577,Z7597,Z264⟩,⟨(R Z1041 u88 88),(R Z4760 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1821,Z5341,Z1821,Z1821⟩,⟨Z2475,Z6874,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7697,(R u65 Z440 65)⟩,⟨Z1310,Z4923,Z1310,Z1310⟩,⟨Z1950,(R (R Z5518 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z559,(R (R Z4110 u60 60) u124 124),Z559,Z559⟩,⟨Z1421,Z5061,Z1421,Z1421⟩,⟨Z2171,Z5666,Z2171,Z2171⟩,⟨(R Z2942 u125 125),Z7350,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3037 127),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z593,Z4198,Z593,Z593⟩,⟨(R Z1463 u124 124),Z5091,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2209,(R Z5720 u102 102),Z2209,Z2209⟩⟩,⟨⟨Z163,Z3430,(R (R Z7487 u16 16) u80 80),Z163⟩,⟨Z934,(R Z4596 u102 102),Z934,Z934⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5238 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z305,Z3639,(R (R Z7641 u24 24) u88 88),Z305⟩,⟨Z1128,(R Z4804 u102 102),Z1128,Z1128⟩,⟨Z1847,(R Z5392 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2517 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z495,Z3854,Z7740,Z495⟩,⟨Z1348,Z4960,Z1348,Z1348⟩,⟨(R u56 Z2038 56),(R Z5553 u102 102),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2734,Z7241,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3246 127),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u1 Z39 1)⟩,⟨Z671,Z4317,Z671,Z671⟩,⟨Z1500,(R Z5119 u103 103),Z1500,Z1500⟩,⟨Z2232,(R (R Z5771 u60 60) u124 124),Z2232,Z2232⟩⟩,⟨⟨Z183,Z3489,(R (R Z7511 u24 24) u88 88),Z183⟩,⟨Z986,(R (R Z4661 u60 60) u124 124),Z986,Z986⟩,⟨Z1736,(R (R Z5265 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u109 Z2359 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z343,Z3684,(R (R Z7659 u24 24) u88 88),Z343⟩,⟨(R Z1170 u24 24),(R Z4850 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1864,Z5443,Z1864,Z1864⟩,⟨(R u113 Z2550 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z511,Z3989,Z7776,Z511⟩,⟨Z1381,Z4997,Z1381,Z1381⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5599 u102 102),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2797 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,(R (R Z7448 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4436 u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R Z5148 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2255,(R (R Z5844 u60 60) u124 124),Z2255,Z2255⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R (R Z7571 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1023,(R Z4743 u103 103),Z1023,Z1023⟩,⟨Z1791,(R (R Z5304 u60 60) u124 124),Z1791,Z1791⟩,⟨Z2435,Z6851,Z2435,Z2435⟩⟩,⟨⟨Z380,Z3733,(R (R Z7675 u24 24) u88 88),Z380⟩,⟨(R u29 Z1266 29),Z4906,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1931,(R Z5481 u103 103),Z1931,Z1931⟩,⟨(R u49 Z2588 49),Z7147,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z544,Z4070,Z7811,Z544⟩,⟨Z1407,(R Z5031 u103 103),Z1407,Z1407⟩,⟨Z2151,(R Z5627 u103 103),Z2151,Z2151⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7326,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R (R Z7465 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z883,(R Z4519 u102 102),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5194,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2283,(R (R Z6780 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z273,Z3591,Z7605,Z273⟩,⟨(R u93 Z1070 93),Z4771,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5347,Z1825,Z1825⟩,⟨(R Z2484 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,Z7705,(R u65 Z452 65)⟩,⟨Z1317,(R Z4928 u102 102),Z1317,Z1317⟩,⟨Z1987,(R Z5524 u103 103),Z1987,Z1987⟩,⟨(R Z2652 u60 60),(R (R Z7201 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,⟨Z1430,(R Z5065 u103 103),Z1430,Z1430⟩,⟨Z2177,(R Z5674 u102 102),Z2177,Z2177⟩,⟨(R u62 Z2965 62),Z7356,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3044 127),(R (R Z7415 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z600,(R Z4219 u102 102),Z600,Z600⟩,⟨(R u29 Z1470 29),Z5096,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2213,(R Z5727 u103 103),Z2213,Z2213⟩⟩,⟨⟨Z167,Z3452,Z7492,Z167⟩,⟨Z958,(R (R (R Z4610 u60 60) u102 102) u124 124),Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5244 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2329,Z6809,Z2329,Z2329⟩⟩,⟨⟨Z314,Z3647,(R (R Z7645 u24 24) u88 88),Z314⟩,⟨Z1140,(R Z4818 u103 103),Z1140,Z1140⟩,⟨Z1851,(R (R Z5409 u60 60) u124 124),Z1851,Z1851⟩,⟨Z2522,Z7003,Z2522,Z2522⟩⟩,⟨⟨Z499,Z3866,Z7744,Z499⟩,⟨Z1354,Z4967,Z1354,Z1354⟩,⟨(R u56 Z2042 56),(R Z5560 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7248,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3259 u125 125) 127),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R Z696 u13 13),(R Z4336 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5127,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2238,(R (R Z5790 u102 102) u103 103),Z2238,Z2238⟩⟩,⟨⟨Z187,Z3496,Z7522,Z187⟩,⟨Z992,(R (R Z4682 u60 60) u124 124),Z992,Z992⟩,⟨Z1758,(R (R Z5277 u102 102) u103 103),Z1758,Z1758⟩,⟨(R u45 Z2383 45),Z6830,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z350 u103 103),Z3708,(R (R Z7663 u24 24) u88 88),(R Z350 u103 103)⟩,⟨Z1186,(R (R Z4856 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1868,(R (R Z5451 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2554 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z522,(R Z4016 u102 102),Z7781,Z522⟩,⟨Z1388,Z5005,Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z5603,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2841 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3323,(R (R Z7453 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z4447,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2265 u60 60),(R (R Z6733 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3543,(R (R Z7576 u24 24) u88 88),(R Z244 u77 77)⟩,⟨Z1030,Z4751,Z1030,Z1030⟩,⟨(R Z1812 u103 103),(R Z5318 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2459 u16 16),Z6858,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3739,(R (R Z7681 u24 24) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z4910,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1940,(R (R Z5491 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z7182,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z548,(R Z4088 u102 102),Z548,Z548⟩,⟨Z1411,(R (R Z5039 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2157,(R (R Z5640 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R (R Z7335 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R (R Z7470 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z920,(R (R Z4541 u60 60) u124 124),Z920,Z920⟩,⟨(R (R Z1627 u16 16) u24 24),Z5211,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2292 u124 124),(R (R Z6784 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z284,Z3613,Z7609,Z284⟩,⟨(R u93 Z1083 93),Z4784,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,Z5358,Z1829,Z1829⟩,⟨(R u49 Z2505 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z471,Z3794,Z7709,Z471⟩,⟨Z1324,(R (R Z4934 u60 60) u124 124),Z1324,Z1324⟩,⟨Z1999,(R Z5533 u102 102),Z1999,Z1999⟩,⟨(R (R Z2676 u120 120) u124 124),Z7212,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z568,(R Z4155 u102 102),Z568,Z568⟩,⟨Z1441,(R (R Z5070 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2182,(R Z5681 u103 103),Z2182,Z2182⟩,⟨(R (R Z2993 u124 124) u126 126),Z7375,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2999,(R (R Z7401 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z579,Z4164,Z579,Z579⟩,⟨Z1450,(R Z5080 u103 103),Z1450,Z1450⟩,⟨Z2187,(R (R Z5695 u60 60) u124 124),Z2187,Z2187⟩⟩,⟨⟨Z146,Z3397,(R (R Z7476 u16 16) u80 80),Z146⟩,⟨Z926,(R Z4559 u103 103),Z926,Z926⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5227 u103 103),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 Z2302 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z295 u102 102),Z3618,Z7624,(R Z295 u102 102)⟩,⟨Z1114,Z4792,Z1114,Z1114⟩,⟨Z1834,(R Z5374 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2510 113),Z6946,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z481,Z3826,Z7719,Z481⟩,⟨Z1332,Z4947,Z1332,Z1332⟩,⟨Z2031,(R (R Z5539 u60 60) u124 124),Z2031,Z2031⟩,⟨(R u113 Z2708 113),(R (R Z7228 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R Z3180 u61 61) 62),(R (R Z7421 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z611,Z4231,Z611,Z611⟩,⟨(R u93 Z1484 93),(R Z5107 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2220,Z5738,Z2220,Z2220⟩⟩,⟨⟨Z176,Z3460,(R (R Z7502 u24 24) u88 88),Z176⟩,⟨Z968,(R Z4627 u103 103),Z968,Z968⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5253,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2334 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z323,Z3672,(R (R Z7650 u24 24) u88 88),Z323⟩,⟨(R Z1145 u88 88),Z4831,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1857,Z5431,Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z7039,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z504,Z3876,Z7753,Z504⟩,⟨Z1359,Z4979,Z1359,Z1359⟩,⟨(R u56 Z2047 56),(R (R Z5574 u60 60) u124 124),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7259,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 (R u56 Z3278 56) 62),(R (R Z7439 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z4360 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5135 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2243,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2243,Z2243⟩⟩,⟨⟨Z192,Z3505,Z7552,Z192⟩,⟨Z1003,(R (R Z4699 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1763 u102 102),(R Z5285 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u45 Z2397 45),Z6840,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z357,Z3719,(R (R Z7668 u24 24) u88 88),Z357⟩,⟨(R Z1196 u88 88),(R Z4869 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z1885 45),(R (R Z5461 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2574,(R (R Z7111 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z535,Z4032,Z7798,Z535⟩,⟨Z1395,(R (R Z5018 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R (R Z5617 u102 102) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2848 56),(R (R Z7306 u16 16) u80 80),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3333,(R (R Z7458 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4470,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5166 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2270,Z6755,Z2270,Z2270⟩⟩,⟨⟨Z261,Z3572,Z7588,Z261⟩,⟨(R Z1038 u88 88),Z4757,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨Z2469,Z6868,Z2469,Z2469⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3760,Z7688,(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,Z4916,Z1304,Z1304⟩,⟨Z1947,(R Z5513 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2613 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z556,Z4096,Z556,Z556⟩,⟨Z1416,Z5058,Z1416,Z1416⟩,⟨Z2165,Z5658,Z2165,Z2165⟩,⟨(R u113 Z2933 113),Z7344,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3021 u60 60) u63 63),(R (R Z7405 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z588 u16 16),(R (R Z4179 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1460,Z5088,Z1460,Z1460⟩,⟨Z2198,(R (R Z5717 u102 102) u103 103),Z2198,Z2198⟩⟩,⟨⟨Z158,Z3417,(R (R Z7482 u16 16) u80 80),Z158⟩,⟨Z931,(R (R Z4589 u102 102) u103 103),Z931,Z931⟩,⟨(R Z1654 u88 88),(R (R Z5232 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2313 109),Z6793,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z299 u102 102),Z3633,(R (R Z7637 u24 24) u88 88),(R Z299 u102 102)⟩,⟨Z1120,Z4800,Z1120,Z1120⟩,⟨Z1838,(R Z5385 u102 102),Z1838,Z1838⟩,⟨(R u113 Z2514 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z489,Z3847,Z7735,Z489⟩,⟨Z1344,(R Z4957 u102 102),Z1344,Z1344⟩,⟨Z2035,(R (R Z5548 u60 60) u124 124),Z2035,Z2035⟩,⟨(R u113 Z2720 113),(R (R Z7237 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3242 127),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u1 Z36 1)⟩,⟨Z615,(R (R Z4244 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1490 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2225,(R Z5754 u102 102),Z2225,Z2225⟩⟩,⟨⟨Z180,Z3465,(R (R Z7507 u24 24) u88 88),Z180⟩,⟨Z983,(R (R (R Z4640 u60 60) u103 103) u124 124),Z983,Z983⟩,⟨Z1733,Z5261,Z1733,Z1733⟩,⟨(R u45 Z2338 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3680,(R (R Z7654 u24 24) u88 88),Z332⟩,⟨Z1160,(R Z4841 u103 103),Z1160,Z1160⟩,⟨Z1861,Z5437,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z7060,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z508,Z3881,Z7770,Z508⟩,⟨Z1369,(R (R Z4988 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2074,Z5592,Z2074,Z2074⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7290,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3300 127),(R (R Z7445 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4411 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),Z5142,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2249,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2249,Z2249⟩⟩,⟨⟨(R u1 Z206 1),Z3528,(R (R Z7568 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1017,Z4737,Z1017,Z1017⟩,⟨Z1783,(R (R Z5295 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6848,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3729,(R (R Z7672 u24 24) u88 88),(R (R Z377 u16 16) u24 24)⟩,⟨Z1200,(R (R Z4886 u60 60) u124 124),Z1200,Z1200⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5475 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z7117 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z541,Z4050,Z7803,Z541⟩,⟨Z1402,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1402,Z1402⟩,⟨Z2138,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2138,Z2138⟩,⟨(R u56 Z2857 56),Z7322,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3341,(R (R Z7462 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4503 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2277,(R (R Z6767 u24 24) u88 88),Z2277,Z2277⟩⟩,⟨⟨Z266,Z3582,Z7598,Z266⟩,⟨Z1042,Z4761,Z1042,Z1042⟩,⟨Z1822,Z5342,Z1822,Z1822⟩,⟨Z2478,Z6875,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z441 65),Z3764,Z7698,(R u65 Z441 65)⟩,⟨Z1311,Z4924,Z1311,Z1311⟩,⟨Z1981,Z5521,Z1981,Z1981⟩,⟨(R u113 Z2617 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z560,(R (R Z4111 u60 60) u124 124),Z560,Z560⟩,⟨Z1424,Z5062,Z1424,Z1424⟩,⟨Z2174,Z5667,Z2174,Z2174⟩,⟨Z2946,Z7351,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3038 127),(R (R Z7412 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z594,Z4206,Z594,Z594⟩,⟨(R Z1464 u124 124),(R Z5093 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2210,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2210,Z2210⟩⟩,⟨⟨Z164,Z3433,(R (R Z7488 u16 16) u80 80),Z164⟩,⟨Z936,(R Z4599 u102 102),Z936,Z936⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5239 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2319 109),Z6803,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z308,Z3641,(R (R Z7642 u24 24) u88 88),Z308⟩,⟨Z1131,(R (R Z4810 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1848,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2518 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z496,Z3855,Z7741,Z496⟩,⟨Z1349,Z4961,Z1349,Z1349⟩,⟨Z2039,(R Z5554 u102 102),Z2039,Z2039⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7242,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3254 127),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u1 Z40 1)⟩,⟨(R (R Z693 u13 13) u16 16),Z4322,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),Z5121,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,(R (R Z5776 u60 60) u124 124),Z2235,Z2235⟩⟩,⟨⟨Z184,Z3491,Z7513,Z184⟩,⟨Z988,(R (R Z4662 u60 60) u124 124),Z988,Z988⟩,⟨Z1737,Z5270,Z1737,Z1737⟩,⟨(R u109 Z2362 109),(R (R Z6827 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z347,Z3686,(R (R Z7660 u24 24) u88 88),Z347⟩,⟨(R Z1171 u24 24),(R Z4851 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1865,(R Z5445 u102 102),Z1865,Z1865⟩,⟨(R u113 Z2551 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z4001,Z7777,Z512⟩,⟨Z1383,(R (R Z4999 u60 60) u124 124),Z1383,Z1383⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5600 u103 103),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u127 Z2828 127),(R (R Z7298 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨Z87,Z3319,(R (R Z7450 u16 16) u80 80),Z87⟩,⟨(R Z750 u13 13),(R Z4439 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1552 u126 126),(R Z5149 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2257,(R (R Z5854 u60 60) u124 124),Z2257,Z2257⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R (R Z7572 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1024,Z4744,Z1024,Z1024⟩,⟨Z1799,Z5313,Z1799,Z1799⟩,⟨Z2456,Z6855,Z2456,Z2456⟩⟩,⟨⟨Z383,Z3735,(R (R Z7677 u24 24) u88 88),Z383⟩,⟨(R u29 Z1267 29),Z4907,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1934,(R Z5482 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2589 49),Z7148,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z545,Z4074,Z7813,Z545⟩,⟨Z1408,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1408,Z1408⟩,⟨Z2152,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2152,Z2152⟩,⟨(R u56 (R Z2865 u24 24) 56),(R (R Z7332 u24 24) u88 88),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R (R Z7467 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z894,(R Z4520 u102 102),Z894,Z894⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5200 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2286,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2286,Z2286⟩⟩,⟨⟨Z275,Z3594,Z7606,Z275⟩,⟨(R u93 Z1076 93),Z4773,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,(R (R Z5349 u60 60) u124 124),Z1826,Z1826⟩,⟨(R Z2485 u80 80),(R (R Z6889 u24 24) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z455 u77 77),Z3773,Z7706,(R Z455 u77 77)⟩,⟨Z1321,Z4930,Z1321,Z1321⟩,⟨Z1989,Z5526,Z1989,Z1989⟩,⟨Z2664,Z7205,Z2664,Z2664⟩⟩,⟨⟨Z564,Z4147,Z564,Z564⟩,⟨(R Z1437 u60 60),Z5066,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2179,(R Z5675 u102 102),Z2179,Z2179⟩,⟨(R Z2970 u60 60),Z7362,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3045,(R (R Z7416 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z601,(R Z4222 u103 103),Z601,Z601⟩,⟨(R u29 Z1473 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2214,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2214,Z2214⟩⟩,⟨⟨Z172,Z3454,Z7495,Z172⟩,⟨Z959,(R (R (R Z4611 u60 60) u102 102) u124 124),Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5247,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2330 45),Z6810,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z315,Z3649,(R (R Z7646 u24 24) u88 88),Z315⟩,⟨Z1141,(R (R Z4823 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1852,(R Z5422 u102 102),Z1852,Z1852⟩,⟨(R u49 Z2523 49),Z7009,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z500,Z3868,Z7745,Z500⟩,⟨Z1355,(R Z4970 u102 102),Z1355,Z1355⟩,⟨Z2043,(R Z5561 u103 103),Z2043,Z2043⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7249,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7434 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z714,Z4344,Z714,Z714⟩,⟨(R u29 Z1505 29),(R Z5129 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2239,(R (R Z5791 u102 102) u103 103),Z2239,Z2239⟩⟩,⟨⟨Z188,Z3498,Z7525,Z188⟩,⟨Z993,(R (R Z4683 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1759 u102 102),(R Z5278 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u45 Z2384 45),Z6831,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z351 u103 103),Z3710,(R (R Z7664 u24 24) u88 88),(R Z351 u103 103)⟩,⟨Z1187,(R Z4859 u102 102),Z1187,Z1187⟩,⟨Z1869,(R Z5455 u102 102),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z525,(R Z4019 u103 103),Z7782,Z525⟩,⟨Z1389,Z5006,Z1389,Z1389⟩,⟨(R u109 Z2110 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2842 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3325,(R (R Z7454 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z4449,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5159 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2266 u60 60),(R (R Z6736 u24 24) u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z247,Z3559,(R (R Z7577 u24 24) u88 88),Z247⟩,⟨Z1031,Z4752,Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5322,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2460 u16 16),Z6859,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z401 u80 80),Z3741,(R (R Z7683 u24 24) u88 88),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),Z4911,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1941,(R (R Z5496 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2603 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z550,(R Z4091 u103 103),Z550,Z550⟩,⟨Z1412,Z5042,Z1412,Z1412⟩,⟨Z2158,(R (R Z5644 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u49 Z2901 49),(R (R Z7336 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R (R Z7471 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z921,(R (R Z4542 u60 60) u124 124),Z921,Z921⟩,⟨(R Z1628 u24 24),(R Z5213 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2293 u124 124),(R (R Z6785 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z285,Z3614,Z7610,Z285⟩,⟨(R u93 Z1088 93),Z4785,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,(R (R Z5360 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2506 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z472,Z3797,Z7710,Z472⟩,⟨Z1327,Z4938,Z1327,Z1327⟩,⟨Z2000,(R Z5534 u103 103),Z2000,Z2000⟩,⟨(R Z2678 u124 124),Z7218,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z569,(R Z4156 u102 102),Z569,Z569⟩,⟨Z1442,Z5073,Z1442,Z1442⟩,⟨Z2183,(R Z5682 u103 103),Z2183,Z2183⟩,⟨(R (R Z2994 u124 124) u126 126),Z7378,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3015,(R (R Z7402 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z580,Z4167,Z580,Z580⟩,⟨Z1451,Z5081,Z1451,Z1451⟩,⟨Z2188,(R (R Z5699 u60 60) u124 124),Z2188,Z2188⟩⟩,⟨⟨Z147,Z3399,(R (R Z7478 u16 16) u80 80),Z147⟩,⟨Z927,Z4567,Z927,Z927⟩,⟨Z1639,Z5228,Z1639,Z1639⟩,⟨(R u45 Z2303 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z296 u102 102),Z3619,(R (R Z7633 u24 24) u88 88),(R Z296 u102 102)⟩,⟨(R Z1117 u24 24),Z4794,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,Z5375,Z1835,Z1835⟩,⟨(R u113 Z2511 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z483,Z3827,Z7723,Z483⟩,⟨Z1335,(R (R Z4949 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2032,(R Z5542 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2713 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R Z3181 u61 61) 62),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R Z612 u80 80),Z4232,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),Z5108,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2222,(R (R Z5740 u60 60) u124 124),Z2222,Z2222⟩⟩,⟨⟨Z177,Z3462,(R (R Z7503 u24 24) u88 88),Z177⟩,⟨Z969,(R Z4628 u103 103),Z969,Z969⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5255 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6820 u24 24) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z328,Z3675,(R (R Z7651 u24 24) u88 88),Z328⟩,⟨Z1146,(R (R Z4835 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1858,Z5432,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7050,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z505,Z3877,Z7754,Z505⟩,⟨Z1360,Z4980,Z1360,Z1360⟩,⟨Z2048,(R (R Z5578 u60 60) u124 124),Z2048,Z2048⟩,⟨(R (R Z2783 u102 102) u120 120),Z7265,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 (R u56 Z3279 56) 62),(R (R Z7440 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R Z4390 u103 103),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5139 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2244,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2244,Z2244⟩⟩,⟨⟨Z193,Z3506,Z7554,Z193⟩,⟨Z1004,(R (R Z4700 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1765,(R Z5286 u103 103),Z1765,Z1765⟩,⟨(R u109 Z2409 109),Z6841,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z360,Z3721,(R (R Z7669 u24 24) u88 88),Z360⟩,⟨(R Z1197 u88 88),(R (R (R Z4873 u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1886 45),(R (R Z5470 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2576 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z536,(R (R Z4038 u60 60) u124 124),Z7799,Z536⟩,⟨Z1396,(R (R Z5021 u102 102) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2128 109),(R Z5618 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2851 56),Z7307,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3335,(R (R Z7459 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4487,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5167 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2272,Z6756,Z2272,Z2272⟩⟩,⟨⟨Z262,Z3574,Z7589,Z262⟩,⟨Z1039,Z4758,Z1039,Z1039⟩,⟨Z1819,(R (R Z5337 u60 60) u124 124),Z1819,Z1819⟩,⟨Z2472,Z6869,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z408 1),Z3761,Z7689,(R u1 Z408 1)⟩,⟨Z1307,(R (R Z4918 u60 60) u124 124),Z1307,Z1307⟩,⟨Z1948,Z5515,Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z557,Z4099,Z557,Z557⟩,⟨Z1418,Z5059,Z1418,Z1418⟩,⟨Z2166,(R (R Z5660 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u113 Z2934 113),Z7345,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3023 u60 60),(R (R Z7408 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z590 u16 16),(R (R Z4180 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1461 u124 124),Z5089,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2199,(R Z5718 u102 102),Z2199,Z2199⟩⟩,⟨⟨Z159,Z3422,(R (R Z7485 u16 16) u80 80),Z159⟩,⟨Z932,(R (R Z4591 u102 102) u103 103),Z932,Z932⟩,⟨(R Z1655 u80 80),Z5236,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2314 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z300,Z3635,(R (R Z7638 u24 24) u88 88),Z300⟩,⟨(R Z1121 u24 24),Z4801,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2515 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z491,Z3850,Z7736,Z491⟩,⟨Z1345,(R Z4958 u103 103),Z1345,Z1345⟩,⟨(R u56 Z2036 56),(R (R Z5551 u102 102) u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2726 113),Z7238,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3244 127),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R Z616 u80 80),(R (R Z4302 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z5115,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2229,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2229,Z2229⟩⟩,⟨⟨Z181,Z3467,(R (R Z7508 u24 24) u88 88),Z181⟩,⟨Z984,Z4651,Z984,Z984⟩,⟨Z1734,Z5262,Z1734,Z1734⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6824 u24 24) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z334,Z3682,(R (R Z7655 u24 24) u88 88),Z334⟩,⟨Z1167,Z4842,Z1167,Z1167⟩,⟨Z1862,Z5438,Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z509,Z3946,Z7771,Z509⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5593,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2787,(R (R Z7293 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7446 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4422,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5143,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2251,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2251,Z2251⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R (R Z7569 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1018,Z4738,Z1018,Z1018⟩,⟨Z1788,Z5298,Z1788,Z1788⟩,⟨(R u109 Z2421 109),Z6849,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3730,(R (R Z7673 u24 24) u88 88),(R (R Z378 u16 16) u24 24)⟩,⟨Z1254,(R (R Z4891 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1925,(R Z5476 u102 102),Z1925,Z1925⟩,⟨(R u49 Z2586 49),Z7120,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z542,Z4062,Z7805,Z542⟩,⟨Z1404,(R Z5029 u103 103),Z1404,Z1404⟩,⟨Z2144,(R Z5625 u103 103),Z2144,Z2144⟩,⟨(R u56 Z2861 56),Z7323,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R (R Z7463 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4504 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2279,Z6770,Z2279,Z2279⟩⟩,⟨⟨Z267,Z3585,Z7599,Z267⟩,⟨(R u29 Z1044 29),(R (R Z4765 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,Z5345,Z1823,Z1823⟩,⟨Z2482,Z6877,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z7699,(R u65 Z446 65)⟩,⟨Z1315,Z4925,Z1315,Z1315⟩,⟨Z1983,Z5522,Z1983,Z1983⟩,⟨Z2628,(R (R Z7197 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z561,(R (R Z4112 u60 60) u124 124),Z561,Z561⟩,⟨Z1425,Z5063,Z1425,Z1425⟩,⟨Z2175,(R (R Z5669 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u62 Z2953 62),Z7353,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3042 127),(R (R Z7413 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z595,Z4208,Z595,Z595⟩,⟨(R Z1465 u124 124),(R Z5094 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2211,(R Z5725 u103 103),Z2211,Z2211⟩⟩,⟨⟨Z165,Z3434,(R (R Z7489 u24 24) u88 88),Z165⟩,⟨Z941,(R Z4604 u102 102),Z941,Z941⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u109 Z2322 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z309,Z3642,(R (R Z7643 u24 24) u88 88),Z309⟩,⟨Z1138,Z4814,Z1138,Z1138⟩,⟨Z1849,Z5398,Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R (R Z6981 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z497,Z3857,Z7742,Z497⟩,⟨Z1350,(R (R Z4963 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u56 Z2040 56),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u62 Z2742 62),Z7243,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3255 127),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R (R Z694 u13 13) u16 16),Z4326,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,(R (R Z5780 u60 60) u124 124),Z2236,Z2236⟩⟩,⟨⟨Z185,Z3493,Z7516,Z185⟩,⟨Z989,(R (R Z4663 u60 60) u124 124),Z989,Z989⟩,⟨Z1753,Z5271,Z1753,Z1753⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6828 u24 24) u88 88),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R Z348 u103 103),Z3688,(R (R Z7661 u24 24) u88 88),(R Z348 u103 103)⟩,⟨(R Z1172 u24 24),Z4852,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1866,Z5447,Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z518,Z4008,Z7778,Z518⟩,⟨Z1384,(R Z5003 u102 102),Z1384,Z1384⟩,⟨(R (R Z2081 u103 103) u120 120),Z5601,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z2831 127),(R (R Z7299 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨Z88,Z3320,(R (R Z7451 u16 16) u80 80),Z88⟩,⟨Z767,Z4442,Z767,Z767⟩,⟨Z1553,Z5150,Z1553,Z1553⟩,⟨Z2260,(R (R Z6716 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R (R Z7573 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1025,Z4745,Z1025,Z1025⟩,⟨Z1800,Z5316,Z1800,Z1800⟩,⟨(R Z2457 u16 16),Z6856,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z386,Z3737,(R (R Z7678 u24 24) u88 88),Z386⟩,⟨Z1278,Z4908,Z1278,Z1278⟩,⟨Z1936,(R Z5483 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z546,Z4078,Z7818,Z546⟩,⟨Z1409,Z5036,Z1409,Z1409⟩,⟨Z2153,Z5633,Z2153,Z2153⟩,⟨(R u56 (R Z2866 u24 24) 56),(R (R Z7333 u24 24) u88 88),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R (R Z7468 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z906,(R Z4523 u103 103),Z906,Z906⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5205 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2289 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z276,Z3595,Z7607,Z276⟩,⟨(R u93 Z1077 93),(R Z4775 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z5352,Z1827,Z1827⟩,⟨(R Z2486 u80 80),Z6925,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z459,Z3774,Z7707,Z459⟩,⟨Z1322,Z4931,Z1322,Z1322⟩,⟨Z1996,Z5527,Z1996,Z1996⟩,⟨Z2670,Z7208,Z2670,Z2670⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨(R Z1438 u60 60),Z5067,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2180,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2180,Z2180⟩,⟨Z2982,Z7363,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3049 u124 124),(R (R Z7417 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z605,(R Z4223 u103 103),Z605,Z605⟩,⟨(R u29 Z1474 29),Z5103,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2217,Z5732,Z2217,Z2217⟩⟩,⟨⟨Z173,Z3455,Z7496,Z173⟩,⟨Z960,(R (R (R Z4612 u60 60) u102 102) u124 124),Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5248,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2331 45),Z6812,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z317,Z3651,(R (R Z7647 u24 24) u88 88),Z317⟩,⟨(R Z1142 u88 88),Z4827,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1853,(R Z5423 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z7021,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z501,Z3873,Z7747,Z501⟩,⟨Z1356,Z4972,Z1356,Z1356⟩,⟨(R u56 Z2044 56),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2750 56),Z7254,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7435 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z715,(R (R Z4357 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1506 29),(R Z5130 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2240,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2240,Z2240⟩⟩,⟨⟨Z189,Z3500,Z7532,Z189⟩,⟨Z997,(R (R Z4684 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1760 u102 102),(R Z5279 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u45 Z2386 45),Z6833,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3715,(R (R Z7665 u24 24) u88 88),(R Z352 u103 103)⟩,⟨Z1190,Z4861,Z1190,Z1190⟩,⟨Z1870,(R Z5456 u103 103),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z530,(R Z4020 u103 103),Z7784,Z530⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z5610,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2843 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,(R (R Z7455 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z4458 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5160 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2267 u60 60),(R (R Z6749 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z249,Z3564,Z7580,Z249⟩,⟨Z1035,Z4753,Z1035,Z1035⟩,⟨(R Z1814 u103 103),(R (R Z5324 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2461 u16 16),Z6862,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z402 u88 88),Z3756,(R (R Z7684 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1292 93),(R Z4912 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1943,(R (R Z5500 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z551,(R Z4092 u103 103),Z551,Z551⟩,⟨Z1413,(R (R Z5044 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2159,(R Z5654 u102 102),Z2159,Z2159⟩,⟨(R u49 Z2913 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3392,(R (R Z7473 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z922,(R (R Z4543 u60 60) u124 124),Z922,Z922⟩,⟨(R Z1629 u16 16),(R (R Z5219 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2294 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z287,Z3615,Z7612,Z287⟩,⟨Z1091,Z4789,Z1091,Z1091⟩,⟨Z1831,(R Z5364 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2507 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z475,Z3799,Z7713,Z475⟩,⟨Z1328,Z4939,Z1328,Z1328⟩,⟨Z2001,Z5535,Z2001,Z2001⟩,⟨(R (R Z2679 u120 120) u124 124),Z7221,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z573,(R Z4159 u103 103),Z573,Z573⟩,⟨Z1444,Z5074,Z1444,Z1444⟩,⟨Z2184,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2184,Z2184⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7398 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38332 ok38332)
