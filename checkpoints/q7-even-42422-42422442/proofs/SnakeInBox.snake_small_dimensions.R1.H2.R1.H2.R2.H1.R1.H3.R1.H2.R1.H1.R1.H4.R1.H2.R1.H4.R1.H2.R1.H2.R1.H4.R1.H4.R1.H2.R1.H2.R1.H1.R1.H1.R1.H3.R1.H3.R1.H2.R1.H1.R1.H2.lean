import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s25968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 138554572243056) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631))) (node (node (lf 2751668233) (lf 819744752580083736) (lf 2751668233) (lf 2751668233)) (node (lf 16174817455) (lf 138549069316126) (lf 16174817455) (lf 16174817455)) (node (lf 102762974726248130400632900) (lf 891797948437413910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 8707836058382994440206) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657363) (lf 1008901984982138926) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565912) (lf 1130512371275055172) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1040507) (lf 127554489745446) (lf 1040507) (lf 1040507))) (node (node (lf 119309428007063) (lf 6715317487938654404632) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091061) (lf 12885491776) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 8707538817509052563464) (lf 6510321745) (lf 6510321745)) (node (lf 3178789) (lf 7674728341350577111096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 138548935098396) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463941) (lf 1130517864806744072) (lf 15906463941) (lf 15906463941)) (node (lf 57731139051561) (lf 9076770938758344933388) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7453250302387237781643) (lf 1008895937198424092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 100064014286888) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 16845684774) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194345) (lf 7231862348601457147924) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822230218758660702340) (lf 107215269249088) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511025036863824265240) (lf 95665967972398) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608356753915930) (lf 1130534361642156102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849793) (lf 129755526299716) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 8456355912) (lf 12953575599) (lf 12953575599)) (node (lf 876611) (lf 8560027915313891016712) (lf 876611) (lf 876611)) (node (lf 3440941) (lf 8707800059272789360708) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 783713201413275678) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806791) (lf 1130538755796418572) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726059) (lf 108861181181966) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 10603749406) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 1080987063388209192) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 16510050422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 127553416003606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171548823) (lf 123156241842254) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558540946620442) (lf 12080185396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130537662458789992) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 129756868477016) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777399830) (lf 8855301930079440338968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 14362001486) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 9076626821371245559816) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 9003056057440805912656) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 819742002056183838) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 1130485979774369812) (lf 7583965257) (lf 7583965257)) (node (lf 16980484269) (lf 6789149494732342476814) (lf 16980484269) (lf 16980484269))) (node (node (lf 149538950201352) (lf 138549404860456) (lf 149538950201352) (lf 149538950201352)) (node (lf 93694038668630720082395158) (lf 100067101294636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1130534359494672422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 91270471270436) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31337759301641) (lf 15033720928) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 1008906378532208694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 8559928836122088685576) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 9076626836764408348708) (lf 3211543) (lf 3211543))) (node (node (lf 1466531) (lf 9298239960631389061144) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 1080980467258097748) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 8560262102494514708488) (lf 15638241445) (lf 15638241445)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 10469572636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1130481580922486792) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 108861046964236) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869319544422404) (lf 107212584845336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131954281660588) (lf 1008900880973791272) (lf 131954281660588) (lf 131954281660588)) (node (lf 102762974726248130400518164) (lf 1130522263792844822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211053) (lf 8781713106670514438158) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283283) (lf 864790095440904244) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1044942876092203076) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 107764488110136) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007049) (lf 711652309242986520) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 107761266884616) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 819741997224230942) (lf 3154485291) (lf 3154485291)) (node (lf 15906513093) (lf 1130533257969762312) (lf 15906513093) (lf 15906513093)) (node (lf 108807456308923179341512744) (lf 6051198666989325418510) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020136461) (lf 85770363232284) (lf 3020136461) (lf 3020136461)) (node (lf 64324987297813) (lf 116553870278696) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 13288824902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177937) (lf 7305739396888977145876) (lf 16175177937) (lf 16175177937))) (node (node (lf 17044108140563) (lf 12885450816) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719513) (lf 117659421818926) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1130531063778312272) (lf 2056413) (lf 2056413)) (node (lf 8389533793) (lf 127556637229126) (lf 8389533793) (lf 8389533793))) (node (node (lf 10478164998020038606860) (lf 783709903281045528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 116556688949320) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 8560226107782356140102) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 95668115193886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197523471) (lf 16845488142) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 130851414065166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86871016292486) (lf 95668450738216) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759972) (lf 16107044904) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 828752501791981604) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 8560027923010472411158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488007) (lf 1597518) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 8265096207105371308084) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 1130537662861443182) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 134155988795496) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 954846689523990552) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868501719538221060) (lf 123153758814286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852597349) (lf 8560172030501967134728) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 8781713156148537688168) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 1008893184392675358) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 7305793436785970806798) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 11543314476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1130512370469748792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 114360215797796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945329673) (lf 16107044931) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 116560447045686) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 7305577260705321746440) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 8707908128071660404772) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 1134990677437808664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 8855446079352376918102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 8855392004271011168284) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 16845438984) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 130851279847436) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572078723204) (lf 734173611149213724) (lf 83572078723204) (lf 83572078723204)) (node (lf 3691421747) (lf 1135002771930857512) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211025) (lf 107762072190996) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 8265006131814288850990) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374647448) (lf 1130537660042870852) (lf 119311374647448) (lf 119311374647448)) (node (lf 1139548161054703804) (lf 127555697705016) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7969822186296669536392) (lf 83567715876888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523358271) (lf 9298167925027583557696) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 127552476479496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260711) (lf 9076770962947600744504) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 1134993975837786142) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 1130538755527983112) (lf 14832672909) (lf 14832672909)) (node (lf 131957033582820) (lf 6789077437138304417806) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049477) (lf 819744752982736926) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 8456306728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 16846225512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913395) (lf 8707836061681529323540) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 117660831105096) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717040857240) (lf 1008901982499110958) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056415) (lf 1044953871208480856) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 135253218738246) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559225) (lf 131949851967560) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 9076770970644182138950) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 8264952079822667284510) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465358) (lf 1130512367651176462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358828) (lf 6789140487533087719438) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 783713206178758790) (lf 4832165923) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 1032232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1130504672680280102) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 7969822184643240591382) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551489900690) (lf 13087260750) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 7305541231908302716936) (lf 1843421) (lf 1843421)) (node (lf 3440913) (lf 134156391448686) (lf 3440913) (lf 3440913))) (node (node (lf 999903581552459918) (lf 8265096191712208519192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295801989) (lf 16912449614) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 7969885227341442498568) (lf 7315693637) (lf 7315693637)) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 12819226791) (lf 86869874950174) (lf 12819226791) (lf 12819226791)) (node (lf 16309215443) (lf 1130531059751780372) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 7674737325460087685134) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1130531062167699512) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 130852890460196) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573011789929414664) (lf 16912449603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8389107757) (lf 123157516910646) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 9002677715489687502856) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 8707691956389057855526) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682161262724) (lf 1008892084880736284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 138552827412566) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 8781713103371979554824) (lf 7449944167) (lf 7449944167)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 1008892086894460956) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 1130494775062216712) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 7969885229540465754124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 100060390408232) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 11007123492) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584161873) (lf 127553281785876) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136348821) (lf 13087719478) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542185) (lf 963865983540903982) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 1130522267014070342) (lf 778323) (lf 778323)) (node (lf 8523800687) (lf 108864805060676) (lf 8523800687) (lf 8523800687))) (node (node (lf 253979) (lf 83571339755544) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 12885934144) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 135249057988616) (lf 876645) (lf 876645)) (node (lf 3424553) (lf 8560181070686570725444) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8264916051025648255006) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963874826322060) (lf 1130494775330652172) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16108036326) (lf 90169483231246) (lf 16108036326) (lf 16108036326))) (node (node (lf 1171471) (lf 89620801503262) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1080980466318344232) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 16846274670) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 101165136543766) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 138546787188803) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 100067638165556) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130537661385048152) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 130855843250256) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 8264961083723387158552) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 14227767374) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 7305739390291907379208) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 9076897071433748742214) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3211639) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 8264961087021922041886) (lf 15906218125) (lf 15906218125)) (node (lf 5436465225) (lf 1071934784021946382) (lf 5436465225) (lf 5436465225)) (node (lf 16175177957) (lf 8560027918612425900046) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435924489) (lf 123156241842216) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 1130522264866586662) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 8560262110191096102934) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 105565330604086) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 78074452492296) (lf 16980353237) (lf 16980353237)) (node (lf 3227925) (lf 7969741127546529169444) (lf 3227925) (lf 3227925))) (node (node (lf 417827) (lf 123155503644696) (lf 417827) (lf 417827)) (node (lf 98530627489893313900199942) (lf 123159530176596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 7969930263337716285448) (lf 6778560549) (lf 6778560549)) (lf 3227973))) (node (node (node (lf 1677795335) (lf 711652308504789016) (lf 1677795335) (lf 1677795335)) (node (lf 16040452239) (lf 9298167906335885885470) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610181) (lf 747682760361295894) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268774) (lf 8560226076996030562318) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46731190542357) (lf 94568939765804) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1107986671322202139) (lf 53332287332377) (lf 53332287332377)) (node (lf 1112522164304265398) (lf 107763280150566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 1597566) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 9298239977124063477814) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 7231799291609604079624) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 8707836071577133973542) (lf 3440927) (lf 3440927))) (node (node (lf 88859811084653856798556166) (lf 95667980976156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 1080987064327864416) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 81373255860236) (lf 7986864231) (lf 7986864231)) (lf 3539279))))) (node (node (node (node (node (lf 286727) (lf 3539285) (lf 286727) (lf 286727)) (node (lf 127005875298439) (lf 100066027552796) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 16107159664) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899151881) (lf 819738699561877528) (lf 4899151881) (lf 4899151881)) (node (lf 16174817453) (lf 10604232734) (lf 16174817453) (lf 16174817453)) (node (lf 102762089264516544363790356) (lf 1130512368188047382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 8781623034677966864398) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190675) (lf 1135002771931029550) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 11543756844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 1130517868833275972) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072827) (lf 129753513033766) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 8264843990133075312664) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 1008911876090347584) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 90169080578056) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 8560172056890246201400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 10470015004) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13624713357) (lf 1130522262853320712) (lf 13624713357) (lf 13624713357)) (node (lf 62129453998121) (lf 8707908114877520871436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 105557948629032) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 12349300792) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194321) (lf 7969732111551181389844) (lf 16175194321) (lf 16175194321))) (node (node (lf 7822230220957683957892) (lf 1008911876090257472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511056563710483300376) (lf 8265096203806836424750) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827037) (lf 1130537660177088582) (lf 1827037) (lf 1827037)) (node (lf 8523751521) (lf 135253084520516) (lf 8523751521) (lf 8523751521))) (node (node (lf 1286173) (lf 774702707247513624) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1008922871206674504) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 8707601867903835865096) (lf 942147) (lf 942147)) (node (lf 3457325) (lf 8560262135479863541828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 783713201815928862) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523106831) (lf 698140415144149006) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 114358739402766) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 1134993975838007326) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 15033172008) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 16509788278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329169461) (lf 130851950936086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834823) (lf 131954482479182) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 1008905279020580916) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130538761970434152) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 130856380121176) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399822) (lf 105563317338136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 117656200593486) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 8781713142954398154832) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 10403086356) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 8560036925811680657422) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 149538950184968) (lf 10939777064) (lf 149538950184968) (lf 149538950184968)) (node (lf 93696104730989123407855654) (lf 9297978762848117375020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 1130537658029604902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 101166076067876) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 15033172035) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 12214452278) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 8707502788712033533960) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 9002902910864219226148) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 1080947481909264408) (lf 1351717) (lf 1351717)) (node (lf 126458200121538) (lf 138552693194836) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443613413) (lf 8707836055084459556872) (lf 16443613413) (lf 16443613413)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 10469621788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 114358605185036) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572078723204) (lf 10201096216) (lf 83572078723204) (lf 83572078723204)) (node (lf 16107700398) (lf 11543085096) (lf 16107700398) (lf 16107700398)) (node (lf 119311307530437) (lf 1130531059885998102) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946257) (lf 82473304375316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321931657349) (lf 98960878886964) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 8264961095818015064110) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 1130531062973005892) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389566573) (lf 108863999754296) (lf 8389566573) (lf 8389566573))) (node (node (lf 828746454143238280) (lf 8264852997332330070040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 117660629778496) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 108860778528776) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326245) (lf 9076689898154307928120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 86866653413406) (lf 11745468587) (lf 11745468587)) (node (lf 14027366541) (lf 1130534357481406472) (lf 14027366541) (lf 14027366541)) (node (lf 13282128667113555558440) (lf 8781316789903305113614) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95118293049483) (lf 774708756708950046) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 131948912115752) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 16845946950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 7969822183543728963604) (lf 16175145169) (lf 16175145169))) (node (node (lf 17044108140551) (lf 13087801408) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288703129) (lf 963865986225324078) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1130533262801600592) (lf 1810587) (lf 1810587)) (node (lf 8389533761) (lf 129755660517446) (lf 8389533761) (lf 8389533761))) (node (node (lf 85837127663780156267462668) (lf 8264925054926368129048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 15033172040) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 7305658325498614562824) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 8707800060372300988486) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 9297942726354516951070) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465414) (lf 1130494775464869902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314408036) (lf 134149948997646) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95667109314694) (lf 98966985670696) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 1135039055815114792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1044925283906158628) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101521842143284) (lf 7305658333195195957270) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118209782210711) (lf 138546787237955) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 116560312827956) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 1130538762373087342) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 135255500439656) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 10201137176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 16107044942) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 8707745983091911983112) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9003074085033454960744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 11745452199) (lf 1080950779504345118) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1130511268542185492) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 7969876223440722624526) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 864785697394393132) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 94566456295468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 1130517868027969592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390102) (lf 118758262374436) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48932092846101) (lf 16107724912) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 8855401025763917086774) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 7969660047360073564168) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 9076843009546522525732) (lf 3391773) (lf 3391773))) (node (node (lf 810742502000967812) (lf 8264852999531353325596) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 123159664394326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 116558702215196) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 738665108095590408) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 134149814779916) (lf 16577781959) (lf 16577781959))) (node (node (lf 10201669766) (lf 89620666974236) (lf 10201669766) (lf 10201669766)) (node (lf 7717969971) (lf 98960878764072) (lf 7717969971) (lf 7717969971)) (node (lf 134704470319253) (lf 1130537656955863062) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194665) (lf 108861583835156) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 105564793733166) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 1130538759554515012) (lf 761939) (lf 761939)) (node (lf 1139548161054572732) (lf 129754720993336) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 972878684850667656) (lf 83568118530072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 1008911878103760960) (lf 4228309039) (lf 4228309039)) (node (lf 123709958062288) (lf 129751499767816) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309863) (lf 8707908139066776682552) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 86869874638878) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 10403020812) (lf 15906414733) (lf 15906414733)) (node (lf 131957033582820) (lf 7674521152677973508110) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537246853) (lf 819741998096760862) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740197) (lf 123151745400872) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 15838961772) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 131954482479176) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897432) (lf 131953073193006) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826971) (lf 1130531064315183192) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 118761215164496) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873428) (lf 9297969744653746339864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 16912449608) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 8707908146763358076998) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3228021) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 98966650126366) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 1130517865209397262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 7231862345302922264590) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739465) (lf 10939334696) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 138546921832488) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1130511269750145062) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 9076626829067826954262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026202252887867526) (lf 14227767363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 138550545711156) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 7969624018563054534664) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 135255903092846) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 1032270) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 8560181037701221892104) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 116558836432926) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 1130537656821645332) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 7969885230639977381902) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 1080958476085649452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 9298113870836938735660) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 1130533261190987832) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928259798) (lf 134151425392676) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330573028832560988180) (lf 16913031292) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107741) (lf 9298167919530025418806) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 82472499068936) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 8560226090190170095654) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113556504708) (lf 10469310492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 14362329174) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 9003074032256896827400) (lf 7986815079) (lf 7986815079)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 131951865233436) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027415749) (lf 828747552714588168) (lf 14027415749) (lf 14027415749)) (node (lf 1908841) (lf 8707754992490189996044) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 100060793061416) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 16845668388) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 130851816718356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6641530511650192507012) (lf 100064014393398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 1008901980485697582) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 1044943975603830854) (lf 778315) (lf 778315)) (node (lf 115457101795695841518534718) (lf 114362363281476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286299) (lf 6641602569237720039448) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 117653516173384) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 6125057697579801018376) (lf 942181) (lf 942181)) (node (lf 3457321) (lf 8707755023276515573828) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 94568603549726) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298791052) (lf 1130512367516958732) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16108036324) (lf 91268994875406) (lf 16108036324) (lf 16108036324))) (node (node (lf 3154370575) (lf 963857187447791646) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447589) (lf 14227767336) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 16375832692) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 108861718052886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 8456306755) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1130538760896692312) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 134154378182736) (lf 3350935) (lf 3350935))) (node (node (lf 34636696838159) (lf 100065759117336) (lf 34636696838159) (lf 34636696838159)) (node (lf 680003) (lf 1135023662652096590) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 7674674271766769500168) (lf 1925315) (lf 1925315)) (node (lf 3178809) (lf 8560262142076933308496) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8855256897381701435422) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 1130537656418992142) (lf 6510223439) (lf 6510223439)) (node (lf 16980517101) (lf 8781388847497343172622) (lf 16980517101) (lf 16980517101))) (node (node (lf 149534520999944) (lf 131954482479144) (lf 149534520999944) (lf 149534520999944)) (node (lf 65424767508503) (lf 8264952087519248678956) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1044926383417786406) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513849524) (lf 8707836062781040951318) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 13745439023113) (lf 1135024762163740739) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 12214403126) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 6051171642093026263048) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 8560036937906308562980) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 9298167903037351002136) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1008922873220038740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733)) (lf 3260741))) (node (node (node (lf 2751537159) (lf 774708756306296856) (lf 2751537159) (lf 2751537159)) (node (lf 8781505959233624260750) (lf 1008893186406088734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1130494776001740822) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 8707800029585975410702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 9298167914032467279916) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 1107986671658254392) (lf 48933972287513) (lf 48933972287513)) (node (lf 135805122822326) (lf 108862791794726) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119307280507029) (lf 138546921832515) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980123837) (lf 138550679928886) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 7305586267904576503816) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 8707908129171172032550) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120682653817520134) (lf 7896017197248293535772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 138553498501216) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 7305586270103599759372) (lf 7449927751) (lf 7449927751)) (lf 3375445))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 8265006121918684200988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 16912466044) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 101164465455116) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899282953) (lf 864780748853870616) (lf 4899282953) (lf 4899282953)) (node (lf 12886327468) (lf 1134993975972691998) (lf 12886327468) (lf 12886327468)) (node (lf 102762974726248130400632852) (lf 1130517865746268182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 8707908115977032499214) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 95668451393582) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 98967723868206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 972885282054144068) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 130853024677926) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 85772107743256) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091053) (lf 12885540928) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 91268592222216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 7674737348549831868472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 10920940896786378424328) (lf 774706000279437342) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15906463885) (lf 1044920334828765192) (lf 15906463885) (lf 15906463885)) (node (lf 13282160193960349040712) (lf 8781695091172493295628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3020005387) (lf 10469531676) (lf 3020005387) (lf 3020005387)) (node (lf 64325255864357) (lf 1008911876090232872) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 16845832248) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 8560027921910960783380) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309060) (lf 1080969474624847936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 116559910174766) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1107994370387132486) (lf 1810643) (lf 1810643)) (node (lf 8523751489) (lf 114362497499206) (lf 8523751489) (lf 8523751489))) (node (node (lf 10478020865789331144716) (lf 6641611576436974796824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 14227767368) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 9002749773083725561864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 8707908145663846449220) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 7895990176750040891422) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806735) (lf 1130485979371716622) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 127552879132686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 86869874860062) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 1135030259721961512) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 16846340214) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798484) (lf 135249997512726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118209782161559) (lf 1335374) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 12080234548) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1130534364192292972) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 135254426697816) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572064459407374) (lf 9298023787849274884120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 15033172046) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8707908156658962727000) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 10603790366) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16175079633) (lf 16845537300) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 7674674275065304383502) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8265006130714777223212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1130538757541249062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 107763145932836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48932092846103) (lf 15033983072) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575917) (lf 1135007169977630774) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 9002650693891923230728) (lf 6510338135) (lf 6510338135)) (node (lf 3375385) (lf 8560262117887677497380) (lf 3375385) (lf 3375385))) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661100425350) (lf 14228111444) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676933) (lf 8781623031379431981064) (lf 15906676933) (lf 15906676933)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 7896161312436369653788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 1130485978969063432) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 118756651761676) (lf 16577847527) (lf 16577847527))) (node (node (lf 83572078723204) (lf 1134990677303123992) (lf 83572078723204) (lf 83572078723204)) (node (lf 16107700396) (lf 95662746484776) (lf 16107700396) (lf 16107700396)) (node (lf 134704738771155) (lf 1130533258909286422) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211049) (lf 90169885884436) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339658901) (lf 1008905283517022260) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638552) (lf 1130533261996294212) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 114852565098911132447113276) (lf 114361557975096) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972861642219094152) (lf 86871619387416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 8855446067257749012544) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714764496) (lf 114358336749576) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 8560226100085774745656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 1008893184392364062) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 1098963530357309448) (lf 15906513037) (lf 15906513037)) (node (lf 13282160193960348811304) (lf 82472901722126) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10537246859) (lf 783715955963707422) (lf 10537246859) (lf 10537246859)) (node (lf 93091568025198314593337380) (lf 589864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 14496784472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 8560117993903508357140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650343447) (lf 105564056043584) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897460) (lf 123156980039726) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 1130534362313244752) (lf 1827027) (lf 1827027)) (node (lf 8389402689) (lf 130855172161606) (lf 8389402689) (lf 8389402689))) (node (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 16107044936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 8560262136579375169606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 783713205037154334) (lf 15906218155) (lf 15906218155)) (node (lf 100948774286038799349235726) (lf 1130511268139532302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144620) (lf 135249460641806) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95668115988618) (lf 100066497314856) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002839869819446395028) (lf 131949851967528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1098968476816801819) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 8560036930209727168534) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6715326495144419672198) (lf 10939777102) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 117659824472116) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1130538762775740532) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 130857722298476) (lf 3375377) (lf 3375377))) (node (node (lf 999886538786652302) (lf 1008889885857792024) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 1135039055815114830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 9076680864566774104072) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 9076897090125446414440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 10603839518) (lf 11745452175) (lf 11745452175)) (node (lf 16309199059) (lf 1130517865612050452) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324303) (lf 8560172033800502018062) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 94562832375852) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 11543363628) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1130522266074546232) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 127554355527716) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846089) (lf 131952335110256) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107765) (lf 117659958689846) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 8559955857719852957704) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 9076897052742051069988) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682631049378) (lf 86871887822876) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 131955757547606) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 117658213859356) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 738675560167014408) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 135249326424076) (lf 16577781927) (lf 16577781927))) (node (node (lf 10201669764) (lf 774708756574732316) (lf 10201669764) (lf 10201669764)) (node (lf 12282405043) (lf 1008905279020367912) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 1107970730551590934) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129722695761) (lf 114359142055956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136316053) (lf 100060390514742) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558553) (lf 95662746697774) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 1130517868967493702) (lf 761931) (lf 761931)) (node (lf 1139548160517701820) (lf 134152767569976) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 972878684850651272) (lf 1008889885857480728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 131954281152576) (lf 4228309023) (lf 4228309023)) (node (lf 123709823844560) (lf 130851011411976) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326247) (lf 7674737355146901635140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 6715389548831227346974) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298791108) (lf 9396248588) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 131957033582820) (lf 8781325797102559870990) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11611119757) (lf 86866250981406) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740181) (lf 639016) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 16846258284) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 90170020102166) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 589891) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532881048) (lf 138550143057966) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728715) (lf 1130533263338471512) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 127557308317776) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 810731504266543128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 1032264) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9076545756577952743432) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 9003056051943247773766) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3277173) (lf 1543577607) (lf 1543577607)) (node (lf 12684992653) (lf 810734802801426462) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 972862741193359374) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 7305649321597894688782) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435940877) (lf 4832387112) (lf 5435940877) (lf 5435940877)) (node (lf 31339772796967) (lf 783720898397323308) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 1130512369261789222) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 8560181045397803286550) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900678) (lf 1080981565829988419) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 12080627764) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 8559919828922833928200) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 135256305746036) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 117657945423896) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8707754990291166740488) (lf 7852564549) (lf 7852564549)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 734172511369134104) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 117658348077086) (lf 16040452263) (lf 16040452263)) (node (lf 8929188018558074372242) (lf 10403102742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110621361578709332567834670) (lf 8560181040999756775438) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 8265105209906579554348) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 1130534360702631992) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805928259766) (lf 135250937036836) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10330573028832560988168) (lf 1335422) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559221) (lf 1008906380545622070) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 6051207670890045292552) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 8707800042780114944038) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 131956428636256) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 9076897037348888281096) (lf 7047274567) (lf 7047274567)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 9298239962830412316700) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513099) (lf 1130504670667014152) (lf 15906513099) (lf 15906513099)) (node (lf 62129454243881) (lf 9076689873965052117004) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 85766739353628) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1008906378532012072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 11140382747) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194349) (lf 134150351650836) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822122132367603810436) (lf 107215269199936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638497305) (lf 11677581358) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007711) (lf 1130531063107223622) (lf 1007711) (lf 1007711)) (node (lf 8523849841) (lf 118760409858116) (lf 8523849841) (lf 8523849841))) (node (node (lf 1302683) (lf 6715389545532692463640) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 131948912164936) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 6789140484234552836104) (lf 827427) (lf 827427)) (node (lf 3375405) (lf 7969930296323065118788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 9297933719155262193694) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970471896088716) (lf 1130531059214909452) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449976939) (lf 101164599672846) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 1080950779504255006) (lf 5301854223) (lf 5301854223)) (node (lf 103916265447573) (lf 14362001448) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 16846323828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 114359276273686) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 13087260744) (lf 87421443301511) (lf 87421443301511)) (node (lf 1007679) (lf 105565196386356) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 135253889826896) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 9297978751853001097240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 1008923970718318670) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8560117987306438590472) (lf 1925283) (lf 1925283)) (node (lf 3211577) (lf 8707836094666878156880) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617434119) (lf 3277175) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 100066161770526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965263) (lf 1107970730014720014) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 9002749776382260445198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225023080049508360) (lf 1335336) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 30239992635415) (lf 98967589650476) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1130531060959739942) (lf 122609976533143) (lf 122609976533143)) (node (lf 1103514964915290292) (lf 8707908120375079010326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 117656200593475) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056363) (lf 1135007169977581622) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 6124958618387998687240) (lf 2072797) (lf 2072797)) (node (lf 3326229) (lf 8707610890496253411364) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1008889887871205400) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 131955623329876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 8707800026287440527368) (lf 16443580645) (lf 16443580645)) (lf 3293509))) (node (node (node (lf 4899020807) (lf 810737553325326360) (lf 4899020807) (lf 4899020807)) (node (lf 12953444525) (lf 131951999451166) (lf 12953444525) (lf 12953444525)) (node (lf 64327403610133) (lf 1130504671606538262) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 9076734911060837531662) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 95668451000366) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 1008900882987483180) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 1130538758749208632) (lf 53332287234073) (lf 53332287234073)) (node (lf 1112522164304265398) (lf 114360350015526) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 12214845494) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 7969669054559328321544) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 9076843010646034153510) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 8264952078723155656732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 15033417824) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 7969669056758351577100) (lf 7449927719) (lf 7449927719)) (lf 3391829))))) (node (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 105563585773596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745221) (lf 1130480481410842632) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926082057) (lf 83567716098072) (lf 40134926082057) (lf 40134926082057)) (node (lf 16107552940) (lf 783720896249823272) (lf 16107552940) (lf 16107552940)) (node (lf 102762974708232082422267924) (lf 972862741730230294) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 8781695092272004923406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670547) (lf 819754099167117364) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 819750794927980590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 1130522266879852612) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056427) (lf 135251071254566) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 6420178589958019465240) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091037) (lf 105561572622400) (lf 16980091037) (lf 16980091037)) (node (lf 123710025179345) (lf 101164197019656) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 7969885253729721565240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 783713199668396062) (lf 1400875) (lf 1400875)) (node (lf 14832771269) (lf 1130531058946473992) (lf 14832771269) (lf 14832771269)) (node (lf 13282160193960349040680) (lf 8781713105571002810380) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3020005381) (lf 1134992876326379548) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864341) (lf 12885426216) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 13154607172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 7231952420594004721684) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 8855401021365870575662) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 1130522267685158992) (lf 1810635) (lf 1810635)) (node (lf 8523620417) (lf 118760544075846) (lf 8523620417) (lf 8523620417))) (node (node (lf 10478164998020038606868) (lf 6715398552731947221016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 1135023662652096584) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 9076536749378697986056) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 7969930297422576746566) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 8264925058224903012382) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 43435743043599) (lf 10403037198) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 94568939094056) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 123153758814248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 747687708499165220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936101522781667380) (lf 6125057705276382412822) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615985488019) (lf 639043) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 7896161325630509187124) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130537662727225452) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 129757942218856) (lf 3211529) (lf 3211529))) (node (node (lf 105014031999119) (lf 864774699795087384) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565910847266882) (lf 1135030259721961550) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315726437) (lf 7969876220142187741192) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 9076843038133824847960) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 963857187447881758) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16107962577) (lf 1130494775867523092) (lf 16107962577) (lf 16107962577)) (node (lf 69826572574799) (lf 8781478919489890746382) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 105564659515436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 1130511270958104632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 108862657576996) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31337759285257) (lf 16107462768) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 8265096208204882935862) (lf 4362575901) (lf 4362575901)) (node (lf 6510338127) (lf 81372987424776) (lf 6510338127) (lf 6510338127)) (node (lf 3424537) (lf 8707836070477622345764) (lf 3424537) (lf 3424537))) (node (node (lf 88255274378863047984037892) (lf 10201579544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457193447558) (lf 1135023662786642004) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676901) (lf 9076770936559321677832) (lf 15906676901) (lf 15906676901)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 8265096193911231774748) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 10402988040) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047))) (node (node (lf 9195012228) (lf 83571339976728) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 11677319208) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1071941933532561430) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525703317) (lf 12080930868) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813353) (lf 819750798149206062) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905638552) (lf 1130534361507938372) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1139548161054703836) (lf 118759604551736) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 972878684850667668) (lf 783709901133512728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 118756383326216) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 9076734934150581715000) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 10603528222) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 1130537656016338952) (lf 15906611397) (lf 15906611397)) (node (lf 13282160193960214593576) (lf 6051207674188580175886) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11610988683) (lf 810734798842003486) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 138546787188776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 15570526312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 8707800032884510294036) (lf 1990771) (lf 1990771))) (node (node (lf 47830836387863) (lf 5235081283) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845495992472) (lf 9298167915131978907694) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 1130537660848177232) (lf 1827019) (lf 1827019)) (node (lf 7584096321) (lf 134153707094086) (lf 7584096321) (lf 7584096321))) (node (node (lf 846763051944411276) (lf 8264952076524132401176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575609) (lf 1135039055815114824) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 7969741112153366380552) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 8781623065464292442182) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221798021) (lf 3178869) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 6715425577628246376478) (lf 12684992677) (lf 12684992677)) (node (lf 100949364581849158054887438) (lf 891797947900542990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13429788193594314407980) (lf 6125057700878335901710) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95668115988614) (lf 105564055535656) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 16912449576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 828753601303609382) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 7305739397988488773654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7895918115861830975622) (lf 8456355907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 123157382692916) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 76974940848136) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 135255768875116) (lf 3408145) (lf 3408145))) (node (node (lf 999903581552459926) (lf 10201186328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369674949) (lf 131949851967566) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 7674737322161552801800) (lf 7852630117) (lf 7852630117)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 1134993975838097438) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1130522263658627092) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 8707745986390446866446) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 94568939372588) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1135001672419491884) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1044936279022436408) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805995245751) (lf 129753378816036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330428896601853558792) (lf 16912769148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094009373) (lf 963870384271835190) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 8707529810309797806088) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 8560118003799113007142) (lf 3473693) (lf 3473693))) (node (node (lf 1026915284114751620) (lf 783712100156768284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1080981566769725526) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 9076842994153359736840) (lf 1892455) (lf 1892455)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 123155772080156) (lf 57728185999399) (lf 57728185999399)) (node (lf 1925323) (lf 747682759421771784) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 9076626823570268815372) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 783715955829489692) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 12080021544) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 1130538756467507222) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194641) (lf 118757188632596) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772715033) (lf 11677532206) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 972886381565771846) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 135252279214136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237595) (lf 10200875032) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 138551351017536) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (node (lf 3375401) (lf 7969885260326791331908) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 774706002561171486) (lf 1417261) (lf 1417261)) (node (lf 990906280788394124) (lf 16845471756) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15638249700) (lf 9076473702282449567758) (lf 15638249700) (lf 15638249700))) (node (node (lf 774704907278172292) (lf 107212987498526) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025331) (lf 138546787237928) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 15973179502) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 91269531746326) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301523) (lf 1597512) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 11677974574) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1130534362850115672) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 129756331606096) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 819738699897421848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1008922871206674510) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (node (lf 3473717) (lf 9076843028238220197958) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 819741998834958366) (lf 15906349229) (lf 15906349229)) (node (lf 62127843434569) (lf 1130531059349127182) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 7969732108252646506510) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435940873) (lf 13086818344) (lf 5435940873) (lf 5435940873)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1130517866820010022) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 8707800033984021921814) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 8265006136212335362102) (lf 1466523) (lf 1466523)) (node (lf 1810645) (lf 8707493781512778776584) (lf 1810645) (lf 1810645)) (node (lf 3195157) (lf 6789149506826970382372) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 8855446045267516456984) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 963886876946251860) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 9076689871766028861448) (lf 7852564517) (lf 7852564517)) (lf 3195205))) (node (node (node (lf 1122313) (lf 702645109250031640) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 123155906297886) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 16845553686) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 8781541969884674048014) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004497941) (lf 1135001672419401772) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 1130537659237564472) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928128694) (lf 101166210285606) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84122774184073) (lf 1032259) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 131953610063926) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 6124994647185017716744) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 8560262118987189125158) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 8264925057125391384604) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 9298240000213807661152) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 78074720927756) (lf 7047274535) (lf 7047274535)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 1080949680932519964) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415693) (lf 1130511267736879112) (lf 14027415693) (lf 14027415693)) (node (lf 62129454227529) (lf 8707836057283482812428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 963856087936163868) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 12214255656) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 11141341222) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074449) (lf 135249863294996) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230220957885309074) (lf 105564055650368) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953443865) (lf 1135002771931119662) (lf 35737953443865) (lf 35737953443865)) (node (lf 680011) (lf 1071965573368102982) (lf 680011) (lf 680011)) (node (lf 8523849825) (lf 127556503011396) (lf 8523849825) (lf 8523849825))) (node (node (lf 1269907) (lf 8264916047727113371672) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 639048) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 7969732104954111623176) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 8560226106682844512324) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 6715398556030482104350) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298741900) (lf 1130537656284774412) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 10940039198) (lf 5301985295) (lf 5301985295)) (node (lf 101716973625493) (lf 117656200593448) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 16509747227) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 118757322850326) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985504407) (lf 117653516173379) (lf 100615985504407) (lf 100615985504407)) (node (lf 417835) (lf 98961281581108) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130534363923857512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 127557845188696) (lf 3482023) (lf 3482023))) (node (node (lf 10551960965571011592206) (lf 819738703521300504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1080981565829988430) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 8707691939896383438856) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 8707908152260916215888) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 9297978755151535980574) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 1130538755930636302) (lf 6510223433) (lf 6510223433)) (node (lf 16175177901) (lf 9076536752677232869390) (lf 16175177901) (lf 16175177901))) (node (node (lf 149538950201356) (lf 548904) (lf 149538950201356) (lf 149538950201356)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130533259983028262) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 9076843001849941131286) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48929945346069) (lf 15033172003) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056347) (lf 963870381587415094) (lf 2056347) (lf 2056347)) (node (lf 1810589) (lf 7305550239107557474312) (lf 1810589) (lf 1810589)) (node (lf 3162391) (lf 8560118002699601379364) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 131951596797976) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 9298239993616737894484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 9076734907762302648328) (lf 15638241477) (lf 15638241477)) (lf 3342661))) (node (node (node (lf 40134925950981) (lf 810731500307120152) (lf 40134925950981) (lf 40134925950981)) (node (lf 16174669997) (lf 9298239963929923944478) (lf 16174669997) (lf 16174669997)) (node (lf 64327135043605) (lf 1130511268676403222) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 8560262105793049591822) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 83418980840614172431630340) (lf 963865983540813870) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 131952938975276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 891820488761327684) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 118758396592166) (lf 1024123) (lf 1024123))) (node (node (lf 119307280507017) (lf 6641530511643681980440) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 1080969471201968192) (lf 12685058205) (lf 12685058205)) (node (lf 6510321753) (lf 8559964864919107715080) (lf 6510321753) (lf 6510321753)) (node (lf 3522847) (lf 9076897053841562697766) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1135030259856408672) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 9076473701182937939980) (lf 7986798663) (lf 7986798663)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p25968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8a375c5a50dd620a4432885882ab055474781691e1d05560b3816d1d2d05460aa801702a1420618c907aa0ff41fc8408eed04363c42840c21f04423b8a83fcd911b0e08746c1507d83b6011c0f5507b93620c7c59e5079a0f23a5c787815d1d7d41e683c8e8f02ca3a2a83cc16b02be3ae2509c0e902351b863618a128db71b842d586daa0ef00740568fec90d321a43d1c84d0f4541d62fa862aa0e708a413350718bda07ca248c4910a7d41be04c80b6a0db1acc2f486d8a0d70e9417f487381d2053a41dc7cb1075079e0ea8033047e079a37dc0e902411bde04c80ca8b2b1bdc2d986fa8b27165429185928f9321cc1a087d30f9141a6172886d90da1ee643087b8a0cf1bd437982fd09c5419617d84e2836b066c0da5063906621464328850a0c30ad408d422d83be08b4013505f85b207ea82ec0190b85416e30183db876e0f6a82cc3b700c20f7242ac84b10a9415e14a8360a0ab05fc102505383ba18442e140f181e2132c23a5051869214fa3c1c78310ca1d1a827c681106141363f088630e8940ee00b801d01911ffe43087fe9fd30ef402183d28d73170c38286b90a7d3c16302863287970ed41e54f0390c61f8275bc1d503cd38fe032808c971b1c145c64bf7876a172c20183ca971b1ad429f49b78546173401b81e89327172c203862a8f1b0c843c688630f75263e36a8712908f03a408e4767874e3fa239ac199072a04b40e046d383320e6406081c28d9b1b4c36685c2839f06740e744c189821cce39e87788e2b2fd438e8bfc8ceb19d45c98b8d0e3a2e4233ac67517f21c845fb46758e4a1cac5ff41258aba1c5208fc11f001e049204ac1db008217ac16081f0812702540058092840b019404940cf803a005c2bd80c880f3002439a873280a721843b3400180aa015c02c805300f201ec0008e411d763bec028827303ba19d43088f2d019e0812398c5cd03cd033e067813f1326263c33989988ceb01441f5c1dd0411000602a805700a601441df800118ea38b475b82730c2e033c1f5901b0af60e9c0e743e583ba413a000c00100ae01448268f0500fb183c813400181b2015c02980510002390c77e82730007077430b8208800301ec03c807d00ae014c028800107ca000c82586751c890f968198f008007077430b82731c8a40ec8224001877e000c03c807d00ae014c0288001209a38ec06783e5029605044db4675a036185c1df80cf02960faa000c5f100f601f402b805300a2097c82680011c7e409c21486131e063c1c31e86870b8e18bc4188731108e1c6433a504f85ee082a826c61700a2409a81dd03b0415127e24e850e891f123c24f853ea09707743058208a0930a6c1b050478aae10ea822c3bf0c120fa2821c295060141060268120a07f40dc3de503d8e321a34601503b828a26423dfc84b0f7d000e02a805700a60144169903b000638b475b8273203540ee169805700b2014c0288e411df609cc13cc1dd0409000e06c807b00fa015c0298051077e40ec77e8c9f1c76328400180cf0196072404f80011df20f9426c84270a7d000e81d805700a2036477e80531c7640cc780807b00fa097c13c8f05000238fc81384290c263c0c0018f06a06b0efc81a400180a240cc78083bf207a0fac3098000a07b01448198f0109be00060008f06a0770b4c02881dd1009209e1de81db009e009a3abc46b0a7d0016002862a8dcf21943ab45f990c6211a002d0371065000e2fc80050006171c343863d0c5620c43988827108e169437386748fbb20743ee50398d560a2a81bc8650f0540d626983e4a0671824813503188f627223c5c0eb06c11cee39d878a8ebb1cec3ae40a183420282138c27104d60d82409c84b102540be04f80c8a05b0efc1f25027877e0f9a3bac3bf204d045e08b8774a0571134814c73f0ef517ce31f8678800317cc0004e3f9c7e09cc77c50278c2e0f9a812c615041508360ee820c9fab15547ea411790d6207a083c117020e009a089c1050226009a0d9c55b0365408e2ab84a8a043184c80fc3bf07d540761df861707d540560cd9014a037077430b820ca027066c80947f190d61fc23adc84b0eb5210642d8840a033154421b50178702202638187148faf21943eb48058c2e082a3fac86b10091cfe39f87f48f3f219c3cf473d8e7a2022806c19b201940562af901386f206d2408c5030fae219440840b58abe02d2808c7b510c21db2806c5612019000600280010b960f2c315900f8fae2194419500d870e06d231dc60d0cf118e631c85a70c75402e2d985b90cf140262d385a90cf1401e184900586aa09ea801c1df03c20d82800c703070a198438b4fff84263bd27fec063011e00340644ffb8e7e1d4c06f476b8f9e1d56433876a8e831d043aa47b390ce1eca7fcc3c1078614fa7fbc3710a9a3f4a7fac2951fe708ac1be83609fe3065c2a681a69fdf0dfc0868fce9fdb06d40d8837f02413fae08a81949fd3067409f81ce9fcf17a41e947b18f021a06431878c8cff19fc2d88680819b033400a80ce8e871d0c3d84fe58e62209c2d24fe384ce3f8643787ad909a1eb23d3c86b0f4d3f7e074802683a306740e84fdd88d612aa7edc7cd1fb321ac3ba4fd790e21df6412877c816b066c05a8fd5870606d23b8c7410ee13f4e0cb80a90352037c7e8c76b10ce1d3a0d9c19b021e06ca7e7c19b0365) (q (ReplayFast.packedGroup 6 0x3b9a852ceeb07ea3b9a851d00b225542762bc81d0a1370b4c37e50818886110472d506784ea418630883eaa0bf18548334fed87fe426a7e9c19b1fd9263e1b78fd290d717dc82f48678bf6430a33bc5fb0ced216e02b885a90c701844314865842e42e2430c03d01152176031808a909b061c858484b87f64442417c60510c9167602e859c905b0ef4852482b876e4272412c3ab2101208e07590608e630754398481d8e06263a0d3c197034d06f60cc81bc838706640e1470d8dfe1c320f4c1d503d106a60cb81a88357065c0d541a5832e06921e3c3b5078d0f261da83c8838b06640e241c1833207020dfc199037d07f60eb81fc87bb0edc1ee41f983ae07e238dc7010e350f661db83d887bf0edc1ef47d3880e428a3bfc7d30efd1dce3e987728fef209441147cb904a1fda39cc7cb0e71002640e80088fd320743f447ef909a1fba3cdc84d0f351d4e42687528f6b21843da479990c21e623e2c8670f891cde43387368f8f21ac3e3481b909621722d2c82f0b49206641685a4902f20ac2d245219032148240ac81b0a411f1e40a85208f8b205c29043418f8e0d023e1c7c506811cde3e1834080131cdc00447398e72002289dc60300c2110c1ed50fb833643ea89cc60f07c543f602d90fca167061c85950898a0a4222863c061218d0c1e1df8306a1c30ff487042d1877e0b42838c1db20e1079e2e981e681e30f0c078505b80c2416a092c70302491b4e2b986d2936f08744db503580e640d27eac19b1fa903ce0cf80f28d771c1435d423583be08d2103c1dd040d06be0cd81ae8363066c0d841b7833606da0f9c1db03e507c60ed81f083db076c0f641ef83b607ba322c7070c891c4e38187128e231c0c388470f8e061c3a14ec1e1053911d61e1847483d7076c0f541cd833a07320e9c19d03a5072e0ce81ca8e2f1c0c38b502580e240921f4c61307d1431603890c4849b077c126504b80da412a80dc075203540062ae9000a26f0d541a78300a24f04dc013508d880e449a0fdc5f703ae44940fd46e790661b9c07f420980ce07741398208a1171a1c31247e180ba075c3f0908b2119428e01c90a2a26b007405b513380d201f2898c3bf09a20c1a7f9c28b1fe60a327fac3a51fe944be03390d28f2b1f2c3ca4641842e1902896c52509c10bb61768360a2571834379504fa09e18a2894c043212d449e01c8993201e428a849c2172125417e10b905f224b413c315512381160034065502583ba0bf4812425584aa18a2890c0790fc5447e0ee82f90c2a081a105c1dd041608241768270a0ef157c83b50d383ba434a841c61321051ff643387fca1470ed42e590a28e97015c315874b222944763b583aca2270edc889511b84b20a3288cc2730ded128603a901c8923128424843cd876a0f3288bc5c90c5543ce0eb81fa8c83075c2fb90f2849b190412650c383ae43f413190c2900b07744025115805605a40445113896e0f72402c2f7100944462e49074a1a71854869483b8e1630023a5c83b0e951f86073815f0269136e0c187e089af136c26b510f8f2a16943e5882ea12301cc84843e9877e01cc26f83e8a21b155c255510b8c120f9e1df806907cd21963508634907f219441f485b842a0b643c6905e9093216c4245109803a0342883c4990a2144162ef90c9893643223e0c86b0f820d02881c25f0509440635986f290c712dc43150fd8bf611241ed4863876e085430190fd05ae431a407c1850fc300fc04645038fc2218c4078502a1ff0774402485f8dda217c3ca44b182ee0242256c4ad0a4a12c21e9c3bd07a543f685783dca1f7156c0d850f98b5219f2319c6070c6543de01e808ea1eb182c86c475f90c61d7a2cec59d0b2e43ce16b81fa8cef112433b50f18586127436e50ef856e09b41b042b5857a0ad41b0505f83ae417a876c63d0c9943ae0738134a12318241df9090a09709cc82550e98b6a16dc01350e784be032a857d0af0fd1439621884230a7d135e26b853e849b09b4126809d0469438e0a28192a1c30164860485f8f96217a414c8651052169286fc66b180543760ee820aa1b7182486cc5df0c6d435e38c8bb4a1ab075c02b905f8c02417a869c2f904151a6e1da802f079917ce34d85f2a1a3182c2ed86a70c6543261de90c8a19f1a8431c50cd8eaa1dda274c02f09d1432e0eb860105be07ea864c04d07a5431e0eb860303f5431630583e4a1871fa485781f8a1830edc2ff84b507b942fe0c48092a17b20e4315509385ae0a9c3c69092a177002c00d85e909320f4a85cc5f705ae424c82784cea16f126c08e50b58fae1f8a859c00b002e42c624e82c3024142be40e8792a1571fa48558624a15b14bc21a44cf8b8e18aa265c4cf099614fa855c81d107109567818830835b09540d6906e89d30ed42ea84790799139e273852d09d11dd603a8774a153141c853c46b09c9429635985e90b85428e23d83cca14317a424c8fe89fcf0ef47f3509f85be424a84ec5ff09760f7284dd07500b2426641c80890e9320743a4509782fe38fa183c61300d20fa2182c305069a0c1a84ac5dd0c6d26de0ea89b6a127075c846509189a60fa2847c00b029d42362fb805d03f50f8e1df83e2a1171e443b1c84b0ec50b4603783e6859b0b441a282cca113153c2bb858c900b01d44025087828215ec2725085821e156c255508389a2) (ReplayFast.packedGroup 6 0x14242c6524d8aa620227f1c6731fc61c6a925d21f0481492630a8206a48f0e84143524586f64782921c37b10113f5e2ba839d0dd23f5a920c37506560eca91fc06d04f148f61f4901d060148ee08681ae8e87179c0f7445184ce1d0c228523986ea0eca7ebc1330e363f5c0e25231a462099a91bc36905220c3c0f282ab243e092291ac5e703d948ce3dc87c2a4631df43d7522f83ee0992916c37523c147be2a791eea4570cfc156522986f20eca0d5c7a50ee206aa913c5eb0bce1c5a912c229048d488e1c38808971b195c20f8b8ca4430e1c0d9521f8f6a1e8290ec5770b21486e0ff906aa4270e1490952198a5e10ea2f2c5e507a5485e3dc8778a42b14242c952138aa6480a908c46f01e5483e3b98802a41b179c0f8520ba01a158412c8808a4130434165520788d6138a171c1f705c548162bb85090b1d2e6e5cd843aa40719744045029a05211423b3c5790ecd1f2638086e905221f22900c39b073a29028ffc61307c52e365c686dca3fb15cc09983d7205607128fdc6e917d947e607b81a6a3ef04647e747c98f921c6a246c48d0a7d47d607a91f38aaa430a8f8c2910f8147be2bb85050b1d1fe630582068e871d0c3fc43e78c260f9a8f6c5eb03d947ae02581eaa3d31cfc22651e78aaa404a8f2c5550369478e039902ca3c30e7c19483b29d971d4c3bd4dab874a0bb413d4d7b9d9635ec030805f1aed35ee7658dab00ba35ea765c05500ae016476551df80ae0ff43018089209a0f728eec17710e5476e2f0804103dd47668d082a5207d456e074817b008a456a7efc06b1fbd475e30181f8a21301ac88481568003000404451d58bee015c88a90f305220e4c34fc7370f52099a31ac69f0c6938be23f8e2ea3a717dc31551d1853e07a28e7c9df239b279438e89e6a397011c0f750b5a16a416a8d9c5ed236547262f0882ea38f1e0c0f451ab809646aa8e2c57b03a10a7635b829ca2ef17b4027917687cb01c41f251c3809617ac16281f0a383201c25e51bf8056059c7f644dd89ba407a8dec0ed08e946ee1398286a37303a415f8120a36f134c80e51b5858207c28d9c04f07a546c620d8427235f1334264853e8eb71d6c0f450bd8e9242f28d6c263222909562f8868f088209528a5c04d229546ae2f091a9857e07c28d3c0752065468615291a0a34b01cc81951a38bb20f2a8d0c5d703d1467e3558638a33b105c322519b852a0c0a81fd03f06411d6e3ad80fe95330c1416b8a98a333182484a51978d560a328cac5e10c6d464e3048636849f01c48bc424b849e082c2d381f103de0acc125827106c20bc413c424f849e0aec0f5503984960d8213bc277075e40e212ac25507b5464616b8a9ea31f00e415181e8a31b010484b518b80ba0b5c8795161a2c220ca8c4c295074a0c0a8c3c52309c946162d39026827704ec07951838bc207ba8c0c52d0b1945fe01d85d922f60a8c8bec7df0e7607a28bdc47b07990c8e15189b7207e0c8a8bcc60b0bc245de86e83eb03e23fd40f751758bda07c28b9c6ab0c6945c62f681eea2df09440f7516d82be45ae88984b70a0544860738097006244828b4c06502fa022a890c3b72242444a8b3c04103d545964db85cd00091ce639c87eb07bd458e033808aa2c340dc0f4515f80d2023a3adc75b0f0d4576021808ea2b712740905159821a0dfc2af8fcea2af173431551158bee08640fc443f80ae086488a44398872149c21f43c980720f22873c60300c21a0487381f8a227017c8895155852a0b1a8a8c61507d54516376881b106d08ce11985c2a2870dd4164513b89721bb2888c8330c4942e685a90fc8c87190c04d8234a01f403c31245f38c0a17ca840c55f21850f2623d83c89d6b097c1434e5f8aa61c3a72bc5c70d2a189272ac2ef02a5190602e86409ca7154421a42a7854e024a728c10901e538be2ea83cc9c5304c41ee4bf786860c2259fc52f0b2118b63038636854f18b475a91492286395c8a2803d216238bc7278ee902b239540c28e29031239445fb8e59054e433c84042a79ca20b5c71480e71caa017c82d87e70ec604d425d8e5f0c0e42541668e5d054e2cfa5fbc05f0c82424c3c78e5d0fae4284729803917ed3ad631691491cae451401e91432172062477490b11dce016c75a8ee31dc20b5c89d86030fd61e540fe8263219e3bc285cc03d216206247738ee908863ad47718eed1dc20b5c10b90b8a1870de47e74e8d8746072a316ce392292395c8a18ee91d6a3bac3168ee69caf3ba472b91491dca0fb47734e57a28a00f48a18ee91d1a38bc86191111caa177c1fa83d31cae142c0c28189214238a47288e5d059a0a9c8a9908122a1454e2ef882ea18705640349045203a430c72c8e4f030a06248508e291ca2424c72e514f963204cc58350b180ce023a852c60722013a368a48e8d030a4292746d149228a00f4774914f0312428416690b10bbe0f4c2858ee71d1a3b8c7798443054e454622f8b42a1633ba48a490b0a29f4524852d0a51dd1453685a83dc973714bc2c6462f80ce419a316c443096e2e6a2cbc62f0b2e18b20e6c5790399452e2528fe6a29301a4816514788320282803c3a5200d45168a08ee8a2873ba489f803d228338e406a8e00a27f0194047513d8bea0f6a895c60f203d444672c83f71ca9430e72b840d1cb142e682d90afa15e431a858ceed07ee))) (q (q (ReplayFast.packedGroup 6 0x2802968c1d101324ab2967c7fd0a92497a966c021019143e62d390f8a597117407052c986aa0d1c16440c38186009a963c103004d4b1616482cb009607ba961c297004d4b06369839924610b7613282dd03794afe3aa928ea57b105c20c82348467400c1198360a5770e3c1c58a58a573011c8c152b783ee38ea95ace391c8a087c1098d59255638ea959c0bb03854ac609981bc8df316ac2d386f8800f001c07f4a6994d22c6c05e8a46a55f2b0c04089d894d302ec05f8a68a55b073c0e8806b01953f6e7ed83aca0730df41599038a557019c13c52a9817a15cc0e152a785660d828cec119036d41762ad905c845f08bc8ce52a58ade070a951c0bb025a06f2950c7cd07594a761d38360a2df011c8b751b786fe46da948c1330ade0702947c54d24c51afe35f8828a5130974115828aa50f028c06d527986fe3f3a935c0bf179147f61ca91fca0a3157482842e987e20ba2665c413199509561fb8254990310246404d318bee34c2932c057251149361fe92868f1300cc3c45077801a41da664c5f119910aa62eb82a887b701641ed50c18ade4302915c55d24c948261bf9208a4170e1490551f986d647e2000c029000110fe209843ea35b177c8b9517b80ae46b201cc03922f539560778e54a1270574849466186e6198288cc06d2231468e01d91a2a3af01848eb51f78bd649e2274c40909d138be01c8e2e89bb183c26e51dd80ca47728dbc55b23ed463e03991b6a1070efc84141ad808a06b2415c05f105545f61d1909c85730de40d9429d85720a728b8c04f22e1453e1bd924ca22b15849305071809e41c2828c7030852106c8288808a1a70e8c93450d1a4560902845c5790a16163a82ecfcf036a0264083504f8a9203e41b981a6a0631544232858aa03b0d941d64d258a96498a260c4c10381347e0e18ecb01c1346e2b7812f0381345e2bc85909a1304fc1d382fe8cc315340d4442f8cc204921a0c38b04520eb41a082d585aa099219cc421085e14fa174c02f0b963fb42fa85cb20ea00bc41988310fae3c0c1e684f325150b9e174833905cd33fe2b9902b037d33be2b5846924d612fa66dc02d0b9a3fb214ec0eb0539333e02b91149997172c80784e89993171c8454cc780ca03a40bb8152994704bc0988a5c8c7f18fc307867885530aa40f4425580c2095264fc44120b5326682781f8992b0b5c0fd4c8f8bb200ec647486780c2219a647ce2f055245f2643c01b20b932060b4903098f317648c74c758f021d7c09a4c638b960f2a12dc04704b5313e027874298870d6c6594c1b90aa1b225b7cc1b16de31e260dcc1b1886309260bc68d17b914e66278c25182e085c60d435b8a720d6c63a91b518c531d629e852b0e86011c027843698c732046074c5d8d222f2a62ac04d1a35305662e8c15184914e61ad8c0f0d52067c2958539033a321c2f3874304a6012c005804f03da0a3462a9279064a0cac2578ca71976318c0a6847f18ea056c4e94c558c72328c1108cae989f313c62a4c87a33e320664c821f195d31e6677821f19912dbe1108b6e98bb317466d82111995317610c821f198d31566778219199d305660b82131829313e110821519b5310e10e822118292dbe612821b19952d7e0a2818e84b7179c12d81ee86b72dbc1ad90d1193d0d6e1ad8ca3041e2d7a5b7c35b194632bc10e8b5e86b714cc29c809302b2060c0c4817d06b62dbc0ee90d325221394868901d19fe31d46548cad18c6329c660805f251d2dbe8da8b6e86b7024c0be818900c6019c034835b16df4a745afd29f19310d6e299853909c60d6c1a883570bb617cc316827b0612310c64f8b5f189e349468f8d1704c60b7c25c8b0896bf32dc0ce8a4318aa317425b82df16122d7c3398b6e9487098c224914f1485310e299835b06a209ec29c84e3190e310c63c8c81191e325425a82631a114a7e0208742a527067c0d09292a53b327c1098caea36b1a9c31c474384a61d0a75bc5eb23691d6e2eb82a90eb5225e44b80a911c91e0e3c189b68f631ec475b43db87e60f6a94dc4990db94a6617b8278a52f0afc25552958a120f8a85bc575038534c62e382190c51000e03a80029a37067c0cd90b69a13112458c486387fa218a682c163096e477a67fccff1a360fc42038d1699ff33fc68483fb1a09346e6988d1aa52716b42d780269a630fbc6985291833e06841de8043004d4a3e23d8502a51b329c1f98ca8a51701641ee528780b2086c9435289842a4a1e0b68088a1d3067c0d090e8a50b2d4c941c72116a94a0634386268f131e240f3527f88160f2a3c4c7890e92000293ec4b305a643ae02a815b21d549ee2688302a18304bc0df481d8ab20e0440e4503896a140c86051778c2e01d48bb5279858207b293bd00d008a495232bc3bd078210d2329c6570ca6170a93ac08101c549ce1d3857b0296073a938c5b30b4e1b72937c54724c549b61d3813f039549ae226880b8e7e202a934c57b0282073a933c3a70292072a932c65b0879092604280e2848b092419b8244a4c70dbc05481a8a4c30e1c389525f88d213cc24252238ac2488a92ac56124a948961b292249ebb368c7b482191eb9495e2b09256a1f7043c87d523b86fe48ea92ec65b0869496e23487c6974b11e45d252598aaa3fba92bc10d24ab0e1c7e75253870e40342168124a4a319cc133524f8aee) (ReplayFast.packedGroup 6 0x2cb404d810d06fe4cd498780bb04520e245238ac30ef61de43d687b913b62dd451c8b60948f4acc9518b7493b704b40fb831726110436979810d06fe4cd452342dd81760e2416e8ac30e9a020406d466f871229e45ff8ac5256602ec337483d94f2276c97c883c8cdf02043374a47a5e6267c4eec9dd131608a405d89cd0ce64b02086c37f021a48ec920834d058e17ac8e5466f9d96036a0d6c03f0239026e0d6838101360d062ae871283b34b5412341ad942e2fec37f81d915ae0e341b3819701362c2c0548229251e4b5c1a087c10ede1c84385828f0f46384c337824103c60b340d6926b1c95248e18a83ac83b3065c979829f12462e445888ae506e602a4947932b03b10536035814c9247248c5fd434186de1da43ce81a506820902337c36f05920b2c0f180f50cdd248e5968375032e026c37f8373161602a4114928f0ed21dbc3d1824103c60b241478295148e1f02338c229048119be5b981a4868303d497442938af6074a133c317010205ba04dc09b142d099697b8b8e8137099436a809b053e2cb458592df01520dbc0cb8bd91a4a07660ec8bfc84cb026c9798a5915f62cbc5fe80a906de065c14f81d9251e2fea0ecc39b0e0208a43b4876f0eaa1dc43d387c10ea61e8c3e7826704ca076406d8247048219c433780570422174c01681e90f021a0487982930682248c7f24b2f81362bec05f8b8317921c845e34afb96222b5e5978721166129665728afb0e422bf251cc39b017e494204dca1701361b541ba92f3165a4bc457c92fb25fe08a43b487a717fa2fd41cd866904cd0b561d181d081370b5404d414b8af6052c0e9464f8c261bd216ac3a32471026e1ba83b3073e285c56b809b07122c2c054836f032e4bcc52c82291472193c0fb8a6901b64b64040898b13ba1c0416a4ad786ea4bcc56b83b281370dd499a809a948f0e4c1cd8b748137291c04d4b238cd64b02523cb0b148e1b541ba838925f629dc50b80bb04520dbc0548b2317f22f6c2a58d25131e1da43b787a70f46099c345824696474acc980877685bb3f6416e92b316e9291e58586d5164627dc69287691fb2291c598839d26890b5616a92b296e74b5412042d58eee1dec39b87ad05a92c2e9798af895af0e7c9a3409b86ea4cd404d47f9815219821f5c3eb0605193e1c48ac5151227c45638a2d0c9e4a3a1c4c399073629ea04dc375261e026a162cda91b3608746d8409b819a026c9798a690ff229641628279249238f498e9312858b37dc71d81f716e5026e1ba933525e60b141ba838915ae0a54163811120de02dc0d0809b06c229a46244ad7858a29a497980a30ff229641c98a3901b62c2c006800b018e2b5a585c0a325e61fe452c83931472036c83780b7002a2b5e13c8ac303ee398410d8e4e94731d347ec8a3926162ffa51cc74f0eaa1d347ec8a392566449a3fccb0b16620e5c56b4389a5e60b141ba834d07120e7c163811120de29a456b8a59158607dc3fc4ad7965e2cc45238ad7219a42da162d2f306ea17ac0f782c5001e002c020934907654b4e29b852909512dce54480a913e129665b992d316ea29643b4839b1fb24aca9a3cb0b16620e5c9a35349873e0e8c13c81950316055c28386d70b6642545619317a62e361c77b82191e214d1e5978b31148e2b5c3b48fd9268b29a485b53438ffa12129a0c0bf01bd4cfe1619254a673152c99c533d872a347a41ac84110694cee2a58367267303e40d3530384263bda97ad2f5171d486e0a1921aa5e74c0c979525f81f2497a99bc5b50b7619e299ac3a307654cce5ec80f9142d448e8918b70a6630d341d95325a64a1de2997c0cd1c594cb63398e48a65702fc5c14ff186e63fc295bc0bb256d130623484c0a59702f496552798a5249e2994c3f11b9d4c9e14a82fe84d30e6c5b88bc504d22faa992c05302e94c8e0e7806b03a14c860458861007e06ba98fc21115854bce5fd92f3171e0a0c38a43eb8c2a01b41f5531d85b6393298dc0630ded19863308fd101b54c6698c821b042a3b8298ccd85041e360a98bd317042e08546c853179e0208846c24d659aca1c2c6b15123862e27627f0c1cb00c6448a134c6e90ce615c41348fe10e354c5610e8ee0a62701b40388e2ca6234bcc5c7530f873e0eca986c06721b946760408ab2907b1dec05d87ad04c909a633982688bf317e441e455b8ab64672134c0bf04d14c2e9598a78a613099419f82e0a60f02f42b98d1e93b7276c5978a7925462dca97cd2f916e548c63349230a5eb2ff497a92f3260b0e0497d4651a23a0692327d0cd2565166632885990c9d147622e92a9017a3fea16ecfd901760b7428e81c2a6070e04217530197b21d5469252ff9a4a2f6295ac45d01bd1fe695a87f91c754bf61a7825ca5e74bcc5fd52fb8cb6049297ccac503ee2cba97bcbfd25eb1c945fa52f38e422ff2978c0bf17894bbe0c081cea5db3f64975c38f25514b8e04280bd25c54ba60f182cca433148c90c42dd83323f643d382dd0f814ace2ba92b2a24f2bf49478a18827b04f489352e780c6023a7fdcffb0ef54b963a087a4947328e494789ea95af2b5c94789f6a5a74b4c56f52e388b2347a970c195227e063a96fcbc5017e2cb296ec39903850bae132833f05d5030e06280c2a5b702ec1cc92a4a5b338f491f8ef6a5af02a4947922525ab1e8c3b752d3a51e)) (q (ReplayFast.packedGroup 6 0x170a0a6c06b029d031e063814c8f371a343448e848f3300343d34793801a002c06447718082022a063c01d002e031a3a6cc870042031a3a0d1ed246a1c3a172c39505c90e5e1cb86e915ae21b4171471583ca2a92365c197033227aa34bc55f0216485a30ec2290f9100260048bfc885f0794040831d0d2d0ab618c8b8e80130024132429d8426376a121c39715ad089605d8d1e801300241bb842f0e2904ae1cd92b2825303dc50740c5a3da48d483e9071014f47ac5c840a5a48e0eca004c09b0d962d3c38a92230c8e026c88a91ed0d7a1584381826506f22b0c0cd8bf515f20da40f28287074200245b88291061e0ab43db87a3048a090c0518227053a06da004c37905a6478412f81e506d2258c4af83790136276456292af0d2e031405180a7014a29dc0db839d0aea03d4158816f0f6e04ac094879b0012088c11287930c3a07f2062c379018a360a0b7c16f03811a5e34b82450f421e943cc8741044a1a6493a46978d261a5c1128b2f24e91b2e04d8b4f0e2a09941bd8ac30ee22dc4148830f142e1d3457c836b03ca1b2c5ec855924861c4c32386bd048a487c15647719586285c3a68af903ca0dac1bd81250c8e09143d28771034a03dc8f089d88d970dac07e86cb1a49485e05981b0a4130d8c1b28ada84b3096414446b98c261ae28f8c777239708a41b48736a33b4b941235175a4aa49dc09042a18f3e1cdc1508242a24f0e142175123861a3f6a85bd0cd25b541a600f8019018d21163ca8844a023408c83684aa9fc716a436c4fe1872647c235bc6b70db1366e5c78d9b16e139861cb8ad70dd204c4834498b93162dc2718c5b70b7a19e238ac71517f5384e18882aa95af15b456b4a0f81f6283a3b5c76b14f137e641a864c9b630a641814da98cb61c3a6cdc30d169d36161c5839116e92f6e1de83c117b648aa5ffc0bd21812f1e3239242970740440d2483d873220f25b9c6090b85052e1d3814a8f871ed43e1486990d21db25b3c38b20391f261c986690ada1f221f5d26d027e0fac6844b618bc207c2597c7990ea12b165a7831d13b129e61b5854b01fa069a534c3952521275e2d386d8939b013c8ba46cb8eda1ed415542e5826615bc172921703811b1e2ee86d8853b0a741b04269801e005c04541bda6063c4204dc09b25e62f1c0de8325051906f69798bc716c20a3204dcbc704ca29a4134809b037a0ea4161c38105ba0eca134ca6904d22734161881d0d961b1a134c9cd16e60b0c9798268939b026c0de83a924d2165416192f30e9a26e470a42c3a5ea4bcc4eb8a790cde026c53482810aba0e0440e81250e262fd421682c317063a546b3845d139929e64eb8b7325e619bc9578d8693af026c0de83a9248126e65b88bfd13171ba45f541bda5ea06f4363ca6906e30e041a041bd837a0dc453486c70daa1b2e1618a69201a4bcc5c1874d1bf10dc653481bd201a1b1c9798b7304d32be45628e04837b29a40de82dd14d20e042ae871314d24bcc36381bd0cde1b54161826913722d9c1b88a0101f2359a134d2f301360a0413441bd94d2026c363838105022dcc0de80a30d8e4bcc3378d871316275a363cb2f25e9166e365859b0d8d09a65fa8a770e9a09a2308c6110cf1262e1b889cd14f2262c0408a2c97f301341634bdb8042004c05b403d807a42c25e4c39d216d2e0e99989d894d32fec38a8b8314d12f1e5c192f4818b0ea40624b918aae10f429a84ae818b4c840628065039506f695781bc97070a0404d4b73a2462b0a5b0c09b06ea0e841d94b2f81360e849204b238d2630a2585cc2f0e1630a24e6d19d13992b0611880ad228d275e4eb8081158109a653c8bc484cf15cc05e845d267906f65b88a7713b22b0c5e28395025a09a405e8779037a014c05182670abe03d40db41bd81b63b2c0de4afb80a61de2386c6490e190b8690b82e0821b0b1c08681ee8cc7179c3314ad78dd21c6a53cc0bd08ba3fec134c3952551026e979809b04d20c9414247578aae1d5a50ccd911b0a084c6c147a78016032a134c26907024bcc330d2fb050d0b7699f911484d309a41ba931084d34c4413482dd07464bcc04d832b165a2be41148a790a464c8c0e880b90cc2157c3a6cac515f1198613c8b2d255e353c70180db26424be43a686610f4e286451c8bc494f32be40da8a79158b02a450b4a79a55e353c9558fe11c0645a403292f9001e054c2bd81d10172198450b42dda5e60b7457c80a9202a285a134c269262119be430803d002a02da1b8c9b901022a72134c0a306e20e8c59692d10af62ff45b88ac303ee09a21b8c2dd25e60a1216ed2f301360cac5968af913b208a4337837105ba29da534cbfd0e422e3a52cc0f502e1291e3bc886980a605ca086c2c70bd60b2a04dd2f3021a0a24434809b06fe4bea434cbfd10d21c845fd4869821a2e3a386c371048e21a438649dd852a4a72086c09b06fe4cd453b809b06fe4cd453492f3021a2cb457c822917ea2c8c5e249ab84522c8a086c09b06fe4bec08644c18ade13cc260483d817648c49594389862e38c2086c10d01360dfc99a8a7683c715c47f1410d81360dfc1d98b2d01360dfc99a8389161608a40868a5913560d341cf82c9148e20f40f1877706e21e7c12080a3202905be3bc805302dd26ae4ee89aa94b348241a6924093b74af41b0410d81360dfc99a8a771616) (ReplayFast.packedGroup 6 0xf8431085c70c3e30a432f8ac887c3014460f93010c1e30ac8d98477139a0a7c8b882370dd6309c33685a10b460f84610840d0d1e308c24c8c2f0d92214c420864d0cc50f8633685a300a2307c980860f1856076c2f69231183246cc23b85ef139a0a7c3758c2707c2210c41f932b10aa20cc31382170d9230741608c2e8cdb076c0288c1f0bda48c460c81d72602183c6158531077e14a4383853b06be1ae461885ef139a0a7c8d9804f0dd6309c3368c2108520f846148843108218f43df88170d6230bc8e18eb7183a1264605821705b20c840b58c228cdb075c8d98477260217bc4e6829f081a308c24c8c2f0d621b244278fe50c7a198e6278c2887c34c043078c2b22e208dc3758c27085230a499590ec80a30efc383835d0a761c141af853106a614a41ac81db076a198c2e5840b18ae48c435c85c30bde183c376805100e601bc03483e1181a0c2413d8c09183230c461582df04c6075c5848b07161e07f433686e5221d1bb6331840b03b6315c918840708063d6460c81d70e0a1c1c1df85c30c1e30ac29885290a760d7c35c8c311842308c2f785cb076a0d4c1ac9035205a303418484b305be2a8410b8c1d0f4230bc35886ed10b220a431e8c6da67e30a2550c7191541315e3318403080e102c1e2835306b217ac2d28c211a4e34bc02080690122425c4078189190a31b493d8ceb2126335a2d2c5eb0bce169c2e583b505a24614028807300ea01a46068c19184630a46178c090bee4d44615863d04c616949a38c308b4b075c35882df0b4a1e563ca81fc8cc71bac3318f59184d1bae0ed85e116e5198e2048405076a34a4699934d0f424d1c6a08d430baa1ac481a8c8b00aa4d3c87f8cdd03ae0b7c30093511a7e315c037902d09661e846a085d5076a0f141ae853b06a614a4375866308ce10f4284804704a241bc6ce83308dd71ac43548d3d0e3218f437553518e0e183c351867898af315c66e81d706ba0d4c69f827b04c62c1c0fe8b0f0f1e19b4414534fa68e0d4c1ac877506114d3681a8cf106a60d64645927b19ba0bfc16b8215153d4c863828613264149ee87f927b094148c63838705077e48c29a5cc2f094e2e92924d1b3093649228dcc04b23714d1e38293468c9f1c14327534987e238ba9a3c61309a21bca9a2c5c70b92351c2148d2e8f431c1438182c10f4142be38286f30dea12cc16990af20b12dce3838705077e2dca99fc6a90cc53406383853b06be14c42948d131a020efc35c527f8052171c93f533399ae334c2148cde8cc71c1c3818662a6571c1c38186850d0e30a4331c2530cc54c8626886fca503171c9404d27a642341c2018d26a64b33b41fd8ce8a643101c2068d02a63b17b4864530f96ee0c545ca530ba6160fdc2018d00a61734541f88d029a3334641f883fb1a0d346668c84071a014c260bb86faa607169c37953018e0e1c140ed83bd0bda170a97fc5cb0b92344297cc37b0e254bde0338f56a5eb172c1f89074a5e712d42ff86eca5e30afc83e4c998bee3262974ca19043e0864770486981f221a499c49ab818226aa96bc5790746073a3dec02f0ba20f323ddc065007e12c22cec2d706421eec3de86810b391ef63de87bb10a21a0496b459f8b3e1b223c6c78d218d4b7e46688cf061a232a96ec25122e14ae612892b8a0b3180c82c52d985a64c3296bc6c90b3e462a77bcee31dee08446c352c7847e364a3b5c76b07594b0e3858da4a57b4cd41bb8286a567005487b45578aae129a90fc375243e0eca7eec54f0a0a3f727f8cff1219a0702958c37b25f54abe0f28ee8a54f18241f152a3873a071266dc21f19b54936016924ca0ef066c83b529d872a4ac2948c3792669422e2a7908a855300dc15444dd80e6137293cc02d1dd1475610c91d4a1a30da4868512180b6448291ec073247936760cd82bf24f2367293ac4d32471371e6e384031bc149ae164914b058d49461b781a88277040c09d524989320b2a923c38f1a3548ee05d92dca47301cc80f4015802a002c05b52318c2e170a7b9c21f04223dca7cbc4731b8e3e5c6f0522b87021c5a90fc34d06860b2290bc0ed0239156e1bf855a852f11bc14b4f9d88163e724eec19d13b93e9e8d98251087111ce2398fa307e63eb27cbc3f11ba111ce1ff840b1f2d04ee239813a9eef177c1e94f6f8dd22e2a7b2c36706ca27d2728c2d9153d125e08e810c852f0a5c728413b852e04ea0dec1bd1dc5123624b848c9ebf3e9c7dd83ff1bb13c4e771823f1e253d6e01f92c7012136866d08f5b1c16034c6c64f5b81aa035c6a74f5980d23d5e020808e9b5f045c0e04da19c8637dc06c8d589b3b0aec95342c59b4236bc6ce8213043e0b126d7cda10442085c1624d9d9b3a08647ab4da19b4236bc107821b058936be7b782111b7936867af8f5b042a36826cfcf651b3e084c10f8dae9b3f367c10c8f589ecb3d946f082111eed13f64cb84fd155938362f486d695af485c70649d395ae275427789d2a42f3ccc06c8d8e965f2cbc5c550698b6611d2643c37f03362f1e80192c306c12e462d985a70dad0b8e1c982e2965f13bc5c44ad789ea13e45ea4ac5802e002c0914aa58b7e16b436e4a0f87220e3c53d495f86f20c2c1d9486da2e248d483e84388f9314ac5e38c4283ff050c0ff83048f4f41f48f581ae8f4b04bc99247a18bd61b623a6d0690e9a)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c0fe86730cd62f82134c7a11a72341c69980070baa09a46378c23000e14a4381853723860afc8f584a71a7217fc10c8cd904fe447a2ffcaaf15521b0c54942699a0e001c2948537008202542538d390baa09a463745d58d0a172c34d43e5808209a615f818304d204821e3c84f0dca1a142ff83e1000e14a429b88170f420f1c68592ff0c4a20c4781882b18fe463460f928b0baa12bc3ae85a707ca334c10c8aac8bab12cc0c08510878f1e8434283e110b206041e384772372175465e46c5800e18922eac47f18c90f1e2ea86850bfe0f1a34dd00f1c5d0f1e00385cb0c4a20cc3eb83c68bab0f843428859030246343d080070a5214dc6a08c270baa1ac434d87db10aa216c4e484af0eba179c69e870b0d89272655480811391216e23b847f237231c234dc5d5000e38bc34d8c7108ee46e242cccb1000e17fc2e5862510623c0c4158c76902f341c372868507c234cc4278817184600bc2e5800707964cfc35187d71a6a34dc4198cc8909f0f84003885910b634cc67685cb109e3364556822125ee308a275c5eb09d5216e42d886b87c232c242dc8590dca1a142ff80070b96216c4358625106620c43eb8f03105631f48c68c1d145300bc631486b8d0a17fc00382210c4a20c4781882b10d6304242dc85b15a121ae8c68c7690b7001c1a583530e062abc39083b31545216637283e110b21c643518d0e90b3342c6738ad10442085c60f92f719a5215e6698ce7109f018443548178082341c2e585ff000e14a429b8095094e34e4312883310621f5c7819349105631bc64482bf26111b961f086e5267e34f40038703102e2ecc003853b0a521c743248aeb04a210f240bc00706960d4c3818bb1175e1c843858b7f1a821e841d946e58dca205c69b8d0f109e214e99f8d44909f172c2ff80070d26189441988310fae3c0c4158c91231a30ac01783ca8c231c1c3084817a012205a421d33f1a6a42fc67948178a7614a499f878da2de10f2372d03d0dc91d7602591a88ddb33cc1108c288dcb0f8437287190d12300a372d33f1a791b5e0c280928d93086467146b98a6e14a4253853107aa13846a38d0d1a6a18d47a746a5842a4352275c7050e06470c275463588f2168625a8bd489d74b4c36b4007800e13ac028d1710c72094402844eb87c2001a21bc6050c690f861af853b0a524cfc95c843c86bf14ec294843704b610d2028c53b0a5201448b884370d4a10f2028c53b0a52197c355843a800f32c4003805119560ffc6084051800e01047ab805116c227341af8d1d1a32024c0338065190633540318c510a620d4c1ac81890b4233a21afc00700a227340208b611eae018c032806706be0fc4658435f8a620d4c1ac8d0b19a6313463f8d19217e1684673405186a63d5c031853100ca074c033800706ba0d6429b835f07c2198c02885e10c5a20bc18484eb04f61ae41f68c5319ae32145218d2c8d730d741a9827b0a62074c6698c4d18fe290c6874051a61601421f0c35f000e0f842f085ed261634721f0c0071eae018c628835f1a2a01040f7825101aa30ea1afc093000e0d7c1f0919f1a390f867ab8065000e320c0338cd500c63144298835306b21684674818907c116860e9830b042e0b5c17f8a29017a2a6a1afcf5702b20a7c032806706be0fec1f886b906161b94364834b06b232242d08c7e8dcb0d2c1ac8cd919a616860c285a08d930b5c10b878c8d730d2c1ac83e10312061467385a1a1420b2a1f0c0070a5214dc68c93252366025494b435fa33e32c2028cd0b07da34a2003c0071eb20f82003c0510dd60efc383853b06be14c429481db0b42342c2f689cd236648c435c8cdd1a86313c3318d3d000e173c6a084990d9234ca331c53b0a52313c96e843a800f168437580511a1614c41df81db0a521c1c29d835f0bda1ae46a1923119ba46cc4e680071a661b243318d408d930a7c8e182c118e233c40b4885a8cc70a7c29b86bd221a0afc678808310b5001e2d086eb00a2342c2f6842b187a00a4980860f1a7e10a469e863d03b648c466e81d70a620efc29487070a760d7c35c8d43236611dc2f789cd053e4c7424c8c711a821ac4364884f10ae3f943ae8083000d168602884110826168430f862304420864313877519a5189e1df87070a760d7c298852903b6013c8b885ed139a4c048d9823724621ae414f860f08ee4ccc6688ce519c23adc8768ce310861ac460d462180ea01f230fc3bf0e0e14ec1af85310a52076c30f91710bda273498091b3046e48c435c829f0bde183c23b86210c4e34dc6a584991a921ac4364884f0d02427c81a8c908c4f4c042f786630d1a189a331d171046e20cc418883f0d02198c336c63d0d0e1932331c663189e34aa331c531077e076c29487070a760d7c2f686b908523d3c69a909f206a3232310d33319c218f43438df92501187e6818d070c3e34443318cd321fe01d425082d300fa12cc2688d0f1a2617c431086b12289198e2fb805726a2343c31088310d0243cc1699035264231fc16f8d128c434a042d1461f877e0f54383853b06be14c41a9852906b2076c2f587a124621ae4680830119ce394466945a180a20efc383853b06be14c429481db0b8a18842e392310d724ccc2d08d030b474cfc68645a186a60d644e691b3268a0b0424c830119da394469d43e180a21bac6138c1f22e2) (ReplayFast.packedGroup 6 0x12cc2798ce704d20c842d3909a85d313b429b8529094e001c554419190d600e402f82e90bea001c0c8847908f630bc63982091326324c4188f032225064602f84ed0a6e14a42538abb0073017c27683e1000e1c14381803907b6342c613805907ca17ac8e192d318e21b7c640816908f60b040c8850319e2350c10a902519b90f961f083db1a16017c27680070a5214dc2538ba51a810f6e2fa803900be001c1ed8c1f0432334c17c933f1a1e343466488311e0643848898d13204a31fa1edc3e50bea017c27680390e0a1c0c25783db0bd6470c16092d30dbd0f6e99f805f09da14dc29484a70bea00e400384d51a8e30a423c8219199613a45d48cdf0faa0be47818d450cce0f6a26ac05f09da14dc29484a70072135427f86c9185d13fe003870308f21c2c5d344d580be13b429b8529094e001c38182f909aa30bc23c8b0b174d135627685370a52129c00384d51a92332441988310fae3c0c93f90fd187e446462d44d5800e2e92257cc1d267e08643768cd1095e33dc66586850d0e184467a44af8a7614a425743e580be00e4003853b0a52088499f83e5095f17ac3c643e5983e13b42948537269500e602f84ed09d60f8401c8cb0841301940bb87708073017c27685370a52129c02080070bea4bfc1048d110072444c64991690412017c00385f509da14dc29484a725fe344401c91131926010467b821719c6409499f862f1a8e458c26a8d488073001c3f187e90fae20e401c8c7307ca33dc10b8ce3267e18bc6a38cc91a91082602f84ed0a6e14a425383d50a62082427f84af024e12dc27185a300be001c2fa91130fd220e429b83d50a6213b409384e30e0a0d4c1ac82ff0dfa18342d0821719ea332499f8cf28b433344669847907b912be27f820900be4bfc27685370a52129c2578ca1042e3292257c5f50082017c00387070b42175425783e518c21f4c3eb88330c4a3324342863b1921175602091688b4345a463f44ff84124bfc02f84ed0a6e14a4253800709fe168423c847d1a2631fc635885702fa46e22d0c20909fe14c41ea805f09da14dc2708529094e01042ea85a122d2325a2eac53107aa13b429b84e10a52129c2ea8bd5042e12d467244ff80be13b429b85f50a52129c00391130fce206c27f84790c6913fe6898cd30d620b7c979420980be4bfc2fa84ed0a6e14a42538007041213fc88987e7103618d423c847d1a2631ac35892f305a60b6c9868ce70b4e1d7231ac4b70a620f54276853709c22f5227fc53107aa017c27685370a52129c97f820909c2010427f9169192e12d42d1c70317e22f54361847908fa2d3415f8c6a89ff14c41ea805f09da14dc29484a725fe08242708007267e18bc2d186b90fd220e466484fe8bab14c41ea84ed0a6e138467e863519cd168e02f84ed0a620f5429b84e10a52129c020933f0c5e1ae48b184d509ff352c31a8d0e89ab4bfc020800706960d64664868721fa18f4419883f09aa05dc16581eb046e193226ac35306b20c0c6228273255508262fa805f000e185481284d5222618bc1048c9121fa311226ac53707aa14c402f84ed204a138c89785f5000e1f9c3f488131072189427f85d50b4611e426a45d58bea1a1c2ea84790c5e343a2eac3dd194913fe81284af0d0e18bc64844d5896e2f5c39184fe895f4cfc64643dd82ca45aa02fc05f06960d4c1d980070e060f1e5da8bb30e422e0217cc6a30c21059e02c802b02ce0222134cf030d021c1c38288d71562170c30a860d19a6343c82d867323ad017e1e383e1000e09a43d0805f1a8235342fa92ff05f2338c1ee8831095e42bc314860d0d1a35221eec2f919c601842fa86811e060f74259859505a6431c257c219217e30ba02fc3c7198a09a43d083e1000e017c26a84af0dca31c2257cd0b05f2337403086030a5214dc07a847f1c5e12bc3ea86811e061f6c82c905b0c1a12cc69f859505a607f43398be489ab0be434287a1000e17d497f84d519a61b9434d8c6685f31c1430a82f90de9135634287a125fe17d400387050dca135482c84b30de6165430682d31086431c10c85d50cf6403c9a4467ba17e307a2ead0bf1815135697f85f52155017e13487a107c2001c38387050a5214dc37284af0baa17d441586f30dea12cc26a82d305f2017c030881720b219ec3f5825f0f29017e6698c6718f638bc02f914c9057001c1f082690dca14a429b87a1095e175430a860d1056334c6338ce108fe305a415c60d04d21e8400383e10dca14a429b84af0baa4bfc2fa881705a61654259882b20b1205e3d0884300c24bfc2fa8007102e44f4415c7e9107220aa421d2ff0bea001c340883110571894349868d10a5205e03085f50616001c86381fd04322eb43358c2b0d26210a2eacd0b18e238bc23f87d50d023c0c3ed85ef0c2a183466e8d3f00c2416482d84b30baa16523edc7050de61bd425982f920b23372372c3e1000e1c143ae82bf030e17142d385e706621bcc17d82f90966024c3728d0b184e337401790590fc61f5c1e546e58bea1c1437984b307aa35ec1ee87e91072189459186e50d26337a372c219215d09a61e383e107aa001c38285310a5214dc6998d071a7617d43d084a71a7209a43728c6f0eba169c37990650de91b961ea87050a6e14c482f8cd900c238bc23f87d50d023c0c82d90590966428c2ca8d370bab)) (q (ReplayFast.packedGroup 6 0x11944a48537106b20d428183bf1e4a39042228f2c8a6f345c29b48358a0620d422184411c9120d6721850308923ce234ec91912f21ba44ac45bb88ca1642281c5bb12ca4cdc232869d0a0520ae326892a8b7716ec40bc92b0fcf1c9c4bc45bb8b7616d43418281266d1f6e19593348f871c2c6b847bd92f21c7c4b947a18ace16123c6d115093a4952376c50923c216521dec3bf077a1bb23b8cffb038513ae27583bf077a3c6c79283f11e69043614a810c8e0f449c5ed46eda51a303a375c547131d1b961088ee8822f045c2c246df864a0eca112c39904491b2635584668d8b0e1c97d46bf870a197438846b9870a480a1e0c55d0781121653c920f09091a9611480c125811a6e3e182aa8cf70e1c0db42cb86ea0b2a33bc55909510b2e14a83250595198e14a83250caf0e7c17f464f859e061c164464d92f21c844b943c187820ef492e45eb8a66163a1e1c5530e060f041e185ea8c77365470880d31c9118d605e8e488bd706742f5463192e625ac38e89788c4f0f6c75f461f8aee138a1afc35f126d18561d191c48c2315e42ffc5550b1d17ae2bc853e8bab0ea493445a58a463f3a2d0c4bb1bf90d7e009801b011e0d7a239c47307fa104c2048f988b330fbc1fd8dc886bf16642d083ef07fa0ef41fd8dc90b5a16d431883bd0b3216841fe83ef06be0fec3558dc88b47101c6e945a18b4216641af85a3077e0ef420984090d563e622d1c3bf077a16641af85a11b86101c3558dd28b4316641de83bf0b6a16b42d08dc3080e18c46e945a18b320ef41df85b50b5a104c20486311f31166e4a189510e4a24822ccc3bf077a3c7479383f31b1d14de00d92cc8a07154432b44eb877e0ef42758f1907ee3c7a275c3ed08063ca21afc35f077e0ef427544ff88164ca2275c4eb1b860fd46e244eb88020fbc6e7435f88120d7a274c0bd1791136e3b687ff09050d7e1df83bd081e0ff47ca42f188820d7a176c2f105d9135603384da895f1a047818e2921e5129e2e6862887cb15e42c743e180863f9a01ac5d100690f2e1e58f3f1e660fdc79343cd879a28ba1edc3db1d7612e479843db896e12d476243cd8c4629f21e5c3cb1e6a0fec79243cb881a0fd479443c58a9e16321afc3ed216a468a1aec68b0c7a19da0c8c03b0799017e2a992f880732b4438f8ace800f00e4003870300bd00e601c85310a52163a02fcbab176a1c7c5d940518d2620ea01cc039139a0d2c1ac924900be064401c930100a21c1c1de87050bda414c4e682c10bde0a7c0038429236611dc1ae8d451a92171c38586930c4a418c2cd435d807210a40c8930100a218542f79171046e001c1ae8f4f0d26171c33688350c490d7600390d6832300e498080510c1632c2028c039139a0b0462780511962017c0c890bf00724c042f79171046e001c6368c2f16461c2c2e38625106a16620c8c039139a0b041ae80511962313c18584ed03224c041e2835f0c324d1430f821919be3384344862686bf00e40288cb100be313c00387030d460d7c66f821915562abc38e8ab086bf00e44e682c100a232c402f86a3000e0d7c3818ce30e161a4c5d7435f80a232c4351800704321a4c555405180a200e21aec0392602181c6588039189e4c04306805f00722734160835f06ba35143858d4886bb001c1af835d17690d7e003870317650d76346871f175a11945d542f9959a1c7c56542e98dd22b42104c75d2219064622a805f8cc600e601c845506bd00e602f803903220f8468e419180be1bac658405f83220d7c02f820884d301942584209807232ac7ac93511855017e0c8835f00be00e438182091a4209a417487a11a461a8c3858acb04320be466a42e9807233a41108d210d46001c55542698d26017a104c19106be4d4465c41d38432015c64c419186be08240e981910be2017c34385c7000e09a417487d706ba0f2c2768ca5044228a430f43cb80be171c01c800703b60f2c110862910621a041ed8d110bd648c468086a519a50f6e0038a288797339c6768cf70fa6470c634435d86be017c0e982090d0e17c40c8826905d21f5c1ae83cb19ce13a467643cb8e0608843858ace86bb0d7c02f81d304121a1c2f8819104d20ba43eb863d0b8e001c38184ed194a088430f8aaf11a2235435f87bc85d317c434385c7000e4442134c05f0b8e001c8888c1f00be171c32380070fae214401a8c0704a245bc83e85eb0b4a0a7c61784791616166a104c1d3032217c402f86870b8e001c104883310621f5c34087a10eea09a460f8c2f006a38bc60382e9181509a63d087d700be171c003826922f6334c67180351c5e30e463382e984a24bc2134c05f0fae0d743d085f10b8e001c17483cb03ae086402b8ccf21e60b4c13443cb99a6312c01a806f0dee30e21aec00704be333c5148cd285d3171c67182e904be333a174cd1118b600d403786f7187d09a612f85f10c7a193c3eb85c704d21ac446f882884d3344c62f803500de1bdc620420980be171c36241d3807232aa0c8c0391eb20104332800706ba14c41a992f725ce023c66a8c5104f601941318b1503a602f4520405fa67e32d201cc03906bd00d601a83ca8073017c27684eb10d617d401c805f09da001c38285290e0614dc0ed84a725fe0644688862b106220dc78187bf222631fc174847d18d6082460f85ff21c24a2c14f82bf1a26) (ReplayFast.packedGroup 6 0x160c486423383ba076c7008e03041e381203dc6e50b6e16bc0ee80110032076c03d8c371c02380c61988dd04260844499828d1c1e353c8af915d22e61a847048e071c160bc4708407b91ba004400f80b704660dfc1c388e311c200640ed82d3051a232403d808f1b0501ee0ed81dd1dc21a142d785c100f6086477686a70d421b647778ef11de6173c38585fd0c7a07f4422864a9193004400f80b704660dfc0f2890e8467004400f80b711c6157c0cd85b70b5e077400c85c103c2076c7e788c9050a0e941198c9b19420844608818310c12326471819b11c216dc2d785c103c2233c46483a504661c0c46d48e38336077400881df003207840ed88e291c31b940ee801103be00640f081db003e097c47080b70336440c471c39f06f20ca41b0808b19363284608821111b9238661b8c3312660a12372c6e511b922e605d80bf1171237e4a2866712cd236e471872111c105966b981651b1d235e1a182fe8dcb2464372489b873e0de4801487583ba004400c81e103b62472372c92111be07740ed887506520a3444d88d701b21b9435586a925d23d1c11f8eec8dcb07740ed86e51df9226e0088019011d21d600880190116226c19a839f076221d40408c11181e400a43ac0a3202a21d246bc1dd03b628646c186a7258d226e05480a3064a236c46b889a9243004400c89211156237c495808b10f602046088c0f126623ac46d833492670e7c498c3b1200524ae193832911ce23ac1c78363075a1f347ec92a911dd24860ee8011003207840ed813f123b3bdc684808a827f0e9c93985b703ba17040f0891d027e1bcc184491d833a16dc0ee80110032076c045887b0102304450c900307620a3435586a1203e23bc6c68d950882362a48cc0110032076c0ee88f5811e4c6246fc1dd002200640ed808f1ded236e1d580a31146235e1bf900d23ca235c04d487590ea02a443d48a3914602a447a48d7924e1cb44b748d186c60c641d648b78b32370a1dfc3a30af24c8c96b917d033a1c0c1bd914f076609341df488987524272435c56b08b221961eb845290b30ea442b44fd86f215548f288591f9d07460e8932309f9216e0f28eea90b34b5c429917c83b302a40ec926e90af15e484e8013039d07061c78a47038112162a580fd0909130609784c08f6300b410880570f6243ca12bc25706f60a32429c099008a004a413c5530af20e1c7e791e524ee42740e78099002506462ec847b03211c1e0ad87068dcf01bc81646d19e7a393406b8d988d9b036c7e881a8887310e48388ee88ca715a46d785848027004c7ef45c380262f1a29ac013190d04f6009813c8187004c0614233802608ca27ec01320b9044e00981128833004c32941078026041a116c01304590f2e00986cc878b004c2e140278026009a14bc405234508262fb80570b9a086c016820921e60a5c044831122c2474a14bc5cd217908262fb85cd0436449209dc6a72235042642b810921b604ec6c584231c12106c06c8f24821304ec20c841b084646cc4e682090212209c42c841b0846216a104c13b0a5e46cc20d83c5084614f429a89cd000e44341608feb10b245dc98b8ad709fa2b0a09dc013082e106420d8421084614d48d98477139a0a7c02785ed03b6214c1048091004e3d6c0ac80e5052e04ec88691e30da23c947048f2b07963ca474985c3006217bc3738e568413019c032820900d23bec75d8f2b0796219479448538836108c027910b1e4a3824047806310a5215e20c841b084646cc4e6886b22520a5c42b882690d746cc20c841b0846273442c9035052e209c42dc06f1b4121667928e0901b2362a42bc06900c63c94704885381aa3902104c0691e160254104459f8b92167c88b485182f6134c24d8510909f012c8bc4843808207c241dc181220e109c20d84ca906b179421d4817893641023f3d151060609e2383c02d00aa022237ec6db20da12a234ec00719351936033880e8b37104c55643c384e64a621e0c3c107862c9c3338b2a878719cc3358bee87832f0c58c8669177d0ef60c18092848b0794122435f9d72361c0ad8e8e804b265c54b831b154d006e007908e8027004c00d8964804312ec793401386be1a7400989790c9a1c94383896a80371f9c34e4013802649642aa850b0dfa2a949304013804a004c40b896480270d7c012801b00421bf41e180130b0e032441a83c10b35004e37e85530e063fe42c88349002620241de86a9004a24f448e8725126520de7ec92469057127488a47bd8a5214c42c846fd804a20aa34ec025125518c697793348b7f02040704537873e14da2dac325208508367838f5304c63932012c20d256200922d6c36f267114de192919a8a070e7468d44eb8102347a1dfce5506c1004e00d801301190096012896512d61c8c4bc420d804a1ef44b240258aa20092068c3f70822370a012c8370aee14cc318853700be0dec1e187030b6a16b4012801b002608340689245064a053c0f8820b212a024427588d7111222dc49892e9025e3b02068c5b50b7e1bcc28183bf0d3a3cf47988f5301a21a4422082811285083641b85770a6e0dec1e185b50b7e0ecc1d0839f0dfa1a74068c0250036055c2da820d0042034428183bf1d8a3cc47a98e4d14863c1a41bc5910c6314dc8a7870306be140c2c38ff90f921aa48cf8cb7195e1a3446d45378c62))) (q (q (ReplayFast.packedGroup 6 0x38540218e9f25ce4bdc0478e4d1e0e01940eb91211d890d7624c91b281ff1dd4798405b81fe39342ef805b233e3cf44508d99221643d441790a11e6208347a98f5506ba46d47a7435d8d2218f438585cf06ba17e432545fb81ae393202dc0ff1c9a177c74f8f45114236648858043105e3cc47a983b700b617ec22487e5085642c470a8f07011e00c404b81d700ca3b141ed80e70e711f96726910b1e62177c4178f531e7a0fd487e87e5109222fc06a8e14917f3d4c7268433007a3d3c106835c84ef10ac13b48a181fe1d66726807701a6385421586d08c17182c8d686d088df393495c827781a6385207fce9f08de002c035806300de01b47628d991e623c1c0ad80e70056095477a918316c203fc7a288bf07fa09dc826905881ff002c5b0829f230608dc3a18f4f217646cc8e48f5508ee3d4c2e7868901fe43b4420875888df11bc77a88c91b321bde95c8e15233e036479e4277a572385466092651e2e036431a82771e7911be237904b1e0d11be0678431a33e3cf212ac8c91b32084401685df001601ac0378ec51e6234147a2910521760f4c74f8f5508ee056c073875a819f074c7a588c91b32084412a802d00ae177c6608cc511a6036470a8049013210c41e98027084611bc29f80cf208a3cc487387450f0202244508f45220a126474f869585523d5212ac5df07f208f68c98f3083a7232c70a81d31b32018c024808e83a7232c70a84331e9e1a5410985cd017232fc661802d082234c40e988331062097c81b86810e6207a411e823b23aa0954798806f0ded232e46480d91b31232602192e6857f17d410982171dea3c5c020929f012a45a47a78f551d8a11e4889916b0fc6057c3eb8e9f006a0afc70a825122cd231e2fa92f5211a20c474f8f030f76444c76248bf80d601bc1ed48a182d2058c74f88531d89226e194859491330f4c449c4270836122c29f450d8a7e46bc2c3850c82a7003c005815291032b445678721154d21f611091be8d070174341413b88b604ea430c00722ed213e003884e8b330ff42cc466d8b8e19b227fc40309fd209e2f89280849f001c127437f86fe209a2dac39f0b69210e2ba92a28cab1784421422f8caa08ba150c36905410bae1c982ea8c3b0da430e4683842e3252330c2531f4d18d6003903883c70e6c0f1424b800e092a2e1c5c3159115fe2bf85c38e462b422bfc5c30afe4ac4564457f8afe16042e185470a8618d44f98387201a488c97d842d15721e3479946358b86449c342828c8b8715145674535a4ce0cc2188c71d12e9077e05a828880470e3c8918a688033008c43080190d8a0c42064cfff1e0d00660ef8861003203220efc02312c1006600c827f1146006413f865b0aba008c43081df202e076c008801f016e380461a807b0a6a0cb41194535919e224c46388cd11964b7c1b3854707160a444408b6683bf004400f80b703b6228404d890d11e202a470081e511b1006629a8861004600640ef85c3017e23ec39389048b87247c393894c83bf240405f89408033077c2de85b70032076c00f865b0196391c71c8df7047e1a0c47c88e5265a23ba0efc1df03b60e1432e825c865f116c9a043118192002209dc0bf0dd50326064887d1249032639787231259022e44c80a911d1008e011838725f6226c4938023070e0dfc1d0920b0cc1008e4308635242614d4008802303b601ec45f808b0b86046c188832f1c0a3a3c09d865b1e25022e2a980110032007c1a188090d5216442bc80c90116368245fc6350a6a154c00c801f11921c3c35485910b2615e406488be919318d443088c90b86484c2d785c10dba142c84585930032007c06481dd03be1a8c13d82848b87154c381801103be006400f83810b86202429986a90b2123261a192fa917f004400c8587011e3682430d2b10c6b2184718863512e922e61d78e3c8c6b006400f80c9128a22fc46f863490c322e40ce870310c122e6493889b92ea1c944b348959e3613fc79a488590ea02ec7fd45eb8a5617aa242c469090922060cb87cd0f9e1f043aa823924a11cd62b4873490fb1c9c4b6487b8152069233dc5610cf50c46188890712260c6c44040c18ce603047eb48758ad248ea430c3a306f6400a422c55117351b969748a191e02084477646d9817a4ad2172c6e905c907062b7812f038114d6008801f224e02da188c53506220c34442453590fa0c54484437f83361c0c1c3900284d322e445680bd11f9078615189b702d640fa09fc96f0e4225d209dc8e710f603dc44a407b8dca0774008801903b6007c03d88c702760c2c0f080b71c02380c108813f1a9e22ac495808a83c31b9403d813b0616231c00881df0032007c471813f050a22ac1d2892b10f6022c0408335182214d209dc8c703ba00440ef801903b6007c11980b70abe078465281bd1dee21d4134919722ba04ec142828d086a0e94350902f04f50786008801f016e231c0ee801903b64c640f0886111d6456418c88e684d3066c44d407b80f623720f0c39f245101ee03d86e503ba00440f081db003e08cc05b819b0abe0dfc1cf837921860bfc8018269263232921bfc01103ba00640f081db050a0e94835837f11ea3b8a1bfc011003e02dc2af81dd0032076c0f2837f263221847f7890e86ff077400881df0032076c00f8ca5037a3bdc29a919710c205fc78685931e1e) (ReplayFast.packedGroup 6 0x3bd40b3868304123b146cc81770211059e002811d093646cc77a8f0700de016c8a58f5502ce36641ff802d1e62468442887811d8a1a0432041679e0e001408e849b00de06140848ec50c821e3c81b8166821301341e985af01d20194084802682cf001408e8185093646cc77a804d0bca3d3c02d81e71c2a023421581fa823b3c1c002806f00b601347a2811d08260fec2068d991e623cf4034842922663d3c7a9882710621a0432084b11d8901be0028f1700de00ac77a406f80de3c5a084c04d20ee211a037c1091b3201bc783811d07fe03fa08ec05b155901be0848d99005a016c002914b1eaa172402b806f02b2061c7a284132132474a037c1091b32016c037859b1e8901be03781091b3200140268cc1198a126c1e985a7023a0ffc2088f311e7a46c480f411d800a013424d85e51e9e04246cc80570bee016c6608cc51322059c08e842b0836109c0768e150a1a079c7988781095e03a476241679e7a074c368406f8212366402d8005002e059c798806f00e63b140fc8f45023a1b420fcc41302c6264208ec04d0936205c08e82bd0856109c0da4167802e015c2fb802d00b600148a58f550b920ffc4c885a91e7a09dc726806b1d8a058c2578f450f02474440b4109877a001202dc00502123c5c0158ef5043e084c6cc84d51e0d00ae2f6875c800b016c7a580051e2e00ac084c221042e059a015c1091e6207e4762824b000a3c5c02d8f4b1d3e00ac7aa887d2126059e6cc8f07008642c2015c1091e62001478b802b00b63d2c74f90a1093236648d983ff02ce1e0c77a41f983f2092e015805b1e9617342e48ef506ba3d520fcc0051e2e016c7a58e9f02123cc4015887d22523662084c0051e2e00ac02d8f4b1d3e33040848ef510c246cc78384991eaa424c0ead0351d89042601580051e2e016c7a58e9f006e08740848d99008642847aa90971d8a424c0ae8f0723b2185c96c410983aa001478b805b1e961dd47838109041107560028f170056016c7a58e9f198217d42fb85f11e623c1c7a98861231e128431782751dea3b142598d99203626dc02a815b01ce0b4c63a400580b63d2c00280318bea133c7984005805633040028f0703f236640188ef5009e17b4125916f00da10fc70a40318056001478381f91b32016c7a5821f006238540ea805b1e9600ac0fc8d99082210ac79e41d5800a3c1c01581f91b320f0c8338f5300b63d2c10f80311c2a10cc7a7863d0d0e173474f803703aa23542538833206e20a415481e90d5e3d5414f85e925350f0e02d8f4b043e3a7c015807500e23cc476283ff0e0e1d1c81b90bb0d2907e6021818922c500c60028f0700563a7c0188f55214236640fc85c70e0e034c7628e4d26260f0a0fcc05b1e963a7c0fc84110ec23cf481b849480630014783802b00b63d2c74f82a90f021d7c01881c703f30ffc798880521fe128493e8ec480633a7c15490371066016c8ab8f4a800b016c7a58e9f00623bd410985971b32015c002800d0016012470a84cd1eaa0aa43c0868103f2034c12f80cb1c99133600280491c2a00c477a805b1e96084c26685971b3200ac74f8cc1198a171c06c87071e7a20ec76245c780b63d2c2e687470e9240dc41c84950b8e18a2002c0311dea133401580051eaa173e2f4849907a5001602d8f4b0426173474f8005055116a60e985fa8b2f42fc01544cd80623bd401581c70213016c7a5821303ea015c1ff84111e623cf4084800d0016012403e8e15092a1e0434081f904be032c106449583ce2282084c4291e9e042411f842b1c2904262148f4f00b63d2c1098e9f006e00ac6608cc50e621e043c28681108207e412f81090cda3d4a084c6a30c1e19f41f185a9099a2262018c02b00b63d2c6608cc50bda45bc70a80312366125485f8d9907fe3cc408491af0dce10fe0698e4c83f701a479e83f71e6100c6015805b1e9600c410c81c68063013c2f681ef198207c431a916f1c2a3adc7aa802b00b63d2c74f8031038f42fc6cc40318b92015c018862b03f620c441c82d30d021d240fc808901a6097c0ac815b1c9a3b140e380c68057016c7a58e9f19823d142e78d99082600ac798843f1e2e133c2cb8ef5009e3adc4308f551e0e172410c874a8b2f016c7a5802b1e62133c7a285cf1b32104c74f85cd043e165c3a58f068b2f016c7a585cf1b32087c0158f31087e3c5c74f8f4502d2104c402818d1321133e2fb85f11e0e18847a9443f80563cc402d8f4b1e8a173c6cc84131d3e088421f8ef5041245940f08f070be20b4c7a98275203510fe02d8f4b1e8a173c6cc822100563cc42098e9f1982218478385f7087e1d2441c84cf0b2e3d3c21485c78d323cf2015ce9f1e8a173c6cc816900b63d2c209802b0bea17e478b822122ca3fb477a85c7189e3d3a2fcc05b1e9617d474f8f450b9e36640b48413005633042fc8ef5009e3adc7aa85c908fa3fb48b682191d8a3c1c038824a8bf305a466d45cf9e8a173c77a87391e62016c7a585f50bf2173474f87e51e2e21243f488390c5618941098f070c5e3d4c3478cc91e7a22862148f4e9093016c7a585f50086444c8b48ec48fcb08748b247399e8a173c77a805b1e9617e455682130d231dd478345f98086016c7a583fb22be3cc22e7cf4500b63d2c2e783fb0bf1173e7a285cf0bf33d6479845cf80b63d2c2fa85ed22de)) (q (ReplayFast.packedGroup 6 0x45a46084035815207dc7014019924e006409f402f805e259a018cc37126208ca017c311003225ba006cc471892400a002c46b0a0a1392000c0011e4600147a5800d07e2102c7988d99005e1dd47ac80c8805f00147a580011e4600342058d9907e23cc40178f591de900be0178f17001a000479180051e960fc4798803b0816366403484071e8a1dd4783880f1d3e26dc3c0868123160752017c0051e960004791800d08163664203805a805b16940e7400d80023c8c0028f4b0b9600d46cc802f155a00c40068625005a20ca006ccc5198200147a582211e2e0864783821f1dea00343498f4e801b179c129874303da003400582bb0566082c13885b1046a0bb413c403b800a133c7a54031800a00c47a54035807a00ec79880351e8a00147a58001118e3c8a01ac0051e9600d4783803b1e624bdc77a85f500ce203c74f90bf0fca3c5a01ec0051e9600f477a821d1e2e016402dd0bf1e89016601a8f07000a3d2c01e8ef5043a3c5c26a8e9f00763cc42fa80011e461f4c3ea8f0322263b140be8204807b00d497b8f0680771a4401ac03b1dea00147a58035042e3c5c0008f231eb242fc79882bf1e8900d601d8ef5006a4a7c7a7403580763bd402080051e9600047918f5901264b9c798808f1c9a00f43eb80351c2a094400a915903d500f6030878f0fc6475c05f913c807700147a58213007620cc01e403b80023c8c01d8005005a3d2a01ec0011e46172c8e9402d8fae318a002c02d1b3200f474f83bd00de3bd40028f071e2e083c01e8e9f00b600b46cc87bb15323b1201ec0051e0e01bc77a805b00023c8c01e8f17041e31e48bf8c8f0f023d147aa8f030bba0164417919f1e623d4c64f8f3c807b016c0378ef500023c8c01e8f4503221f6442087dd08f603d401e8f45000a3c1c0378ef500023c8c2ec805b03ae0ed431c919f0d0a1a843538f3d1ea63d3c2c985830bfa18f45d188190c9612b404d86af0e121b1a037c05b005a36640008f230bc201048858f3100de3d140448e9f018e062404a80910c6e3d5403186051c5e393485c8f52818f00b46cc806f1e8a4634762805b000a3c1c78b830505ae2d6a044c02d1b3201bc36b8f4480df00b46cc910b09da022474f91ab00de1eec2734089886246543028f53005a36648858f3100b6001478380011e46110482d87e30fae0f22037cf17000a3c1c0168d9922163cc430191db0caa0df402d80011e4633148e18f5508f20f747628cc723ba44dc4ee405b805a36640008f2300b63d141f7910b1e61016e02d8ef50bc208f40028f07007a3c5c0168d9900b63bd48c68ec505ae01748ed8237008217840008f2307da180c79e843725ce3d4c10681fd0f1e20fc94f8f4f0ba21a24876405b807a3c5c0008f2300b23cc41f6843080b30004791803b000a3c1c107802d1b3201a43049091101e42547628e9f1eaa0574073847f0eb500f60e3802d800a3c1c0008f230dee3bd48cf8f3d219e3d4c016919305e23cc2016c0051e0e17f410880011e46176401781d7076a176c2ee8f4f1eaa0a5c345863d0faa1f643ef8fe510821cec32586c103d100168cf80cf007a38548258e4d233e035479e400180b63d2c00090f51e0d0006002805b1e9644147a280011b3200b479881f500c2180c3dd8ec507b623248a98e4d1ea60834049844903060f7c78b87eb05ae1e52016c0011b32442c02d8f4a8003016c7a580591d8a00048d28f308003001402d8f4b005a3bd48d58f171982013402c8ec5049e3c1c10a80e9220a3d140b681db198a0ff40378e4d00d6214c0098e15013e00a400091df0e8a12cc34090c705a6055c0e48491236501be0168ef500b63d2c6608005009a0164762824f1e0e44147a283fd23563c5c10a88671ea618148d680d71e790166002805b1e9644147a2802d1dea46ac78b8cc100b23cc44318f07109e01b42374059800a016c7a59105005a3bd48d58077024e064c7a28f1702da177c0269033234e452c1e980171e0e3d5423b82150b3a0a7c83880b5023500b602d8f4b005a3cc48d38f070eb20954819402d80b63d2c03b802d04223c1c825860a805b001402d8f4b220a3d141fe805907aa00b40638f0700de3b141ed816301121d1478183d92096393422182771e7901be0638f07000a016c7a591051e8a431478b806f22963d52067d04b0da1031e002805b1e9644147a283fd005a177c0268cc1198a34143018ec5019e3cf42158429083638541e98f4f0922174c0f3823f0f121e043d881590d020b4c06991d71c9a097c0e480c6819f00b4002805b1e9644147a28d051d8a035c726806b019d01be2eb802d249a0a9410d91c680b70014026914b1eaa172402d806f021203fc6cc811d1dea00b48d090371066059c2f28f4f104e3d4c0fc907503a507e61ff81d38c423cc20b3c11d1dea01bc002914b1eaa016c07f8d99005a468481b88330f0e215415284770936167c2098f44823b03fc6cc810903ba00148a58f5500de016c2e4804d236611dc24d87751e8a3cc4209816d0bea45ac7f689cb1d8a00a4082811500e2385401380af20e103fe0848005009a019c07f8ef50bda46cc0f88115012103fe08e8f45021201bc02d800522963d5407f800522963d548d08033007a385207fd0371066212c07f411d821219340024109800a452c7aa806f0b923c1c08e849b2366) (ReplayFast.packedGroup 6 0x30c2a5819706524784922834512f60aa418141c78186152c0cb824f076a0eec1db84bf047a201c37f87fd12f6074c24041c3818613c449a41a3926a030c09f84f1118a04fc121824f01860edc1dc917d25ae02e40938cef129d04fe12780c3076a0eec38081f50ada070c0cb854b03b61fec0d1813f09e20a5c0ea84830902049c37480f501fa1af496b88b3059622ba09fc56d0e0204fc403824f018622d496b8127052e07ec27989150ece221a0d1c1f50ada1c0406181c30a96065c09f877703b61da4127839d1a36068c4438a6914f22454916890a8347070c1ce81f50ada1c04061854b032e04fc3bb8d1b03b61fec3f681a30486093c1da83bb076e13c420a829703aa120c03b812702661b8c07a80fd057a062c1958910838722942a881c703ea15b4121824f01860ed41dd808b218603d40e188b509e20cf4241887905da20020e1c24f0aa2430c07a81c703ea090c06183b5077606640ed87fb090613c40e141c7849e030c2a481c703ce15040fa856d04860ee49588465114e345c05a8281118623dc481839d017a19cc114845083cf4ac44a541c7928e07d42b68243049e0edc1dc81c70ff61fc4226844b0172199c8be81e71179071e0fa81c70186152427684f10b2624e4929889c838f030c2a48541049e0ed44b8805f0d7a071c07a90c3114907d63808243049e030c0ee83b504ee227c0fa85550116430c45d80f5070615244ad925300be24fc2c981e70d7a13b43f987fd038d0e0e0ee824f011622ec0cc8243027e1fcc0f3893e84ef1c04121824f018607741db83b9032e152c13b813f0fe624fc22586670ce6255414088fe84ef077413b42438186090c2a48383127211644a54383849e0dec97d893508c225a2121c97708aa15442c885790ac6164c276824f018611dc0ee83b507760ee438082090a220cf445281970a42075411e87ff0dc61ba40938483122e03f4121433d849e030c1da83bb076e430c1bc80f523c2120c3fd87f503b612f40cc86e911650af612780c310ee220c07e853710fd0aa637f86e303a9090e29b8910841307744ab41db87760ee4380856d0f8d030e061897683ab0eec1db82a8818707744ab824f048608240ed81f512a60ae449a80c311820754445424383b62292104c1db0412093a0fac1dd0ada15d444f808b1175076e15e824f03b607741db83b912a6255c0fa850b0b2611544a3833d0cce1c7422589710e7e49144378243122d0cf62328968857b076c845895283b7093c0cb870103ba24d44ab888b057a15b40ed88c125ae0efc09389710a9a08f214bc7010ada08f20eec3830a0a07744a942338aee16ea0eec3830a1213b419e8233067a093c1c1850909da0f0c40088030fde1dcc4b8888b126a4ac414b91270b5a07721e1c54b049e0e0c28484ed076a0eec241848101f21af402f888c867b22942a88577067a0f0c1278551218603d41c184ed076a0f140e386bd00be25c21e2c7fb0fe2093c04585510aee1644929894b1186079e2b981e68787093c2a890c301ea022c1c1850909da0ed41dd8549090620043f783c3078a0a5c44543c58a9222d40cc81c3838624ba1e1c577067b11542c841dd91e6118447641c387760edc1dc81c3017a15cc19e81dc877b15dc2ff43838aee15442c7435d85be1f820fac1f51181093e1278928847b0eec1db823c800b15dc002434d8e7a12fa15fc6d52001093e15f8579049e0c4623285510b210bc60248fe6857f24d44a3845911820afc4a342ed8fde0a5a16bc57905750afe1c781c2857b255c061c4f7111502c6271861305a102ae1c18fd501563f3c05880c28577154c2c741c3817a070a154c13f23810a5e1da83b701061052127c24f12d109de2b8893e84970b4c12542758b2a0002134c069011909561b3831b223a47e2127c72512ed092e2ca86e9000108ce119888a847b04fc40384be846715341da83bb01f2136c827421ba41e4ce2106c8c5011622a2104c08b114908162bc85550b21070e1db83b90ae640ac0e141fb87760edc37484c683f315d438d41f58ae615d44a741e7876e0ee405e844c83bb47a440a41db8ade07560ea880d0efe140a0eac3bb076e04bc25f41d38d7a017a0e8c4550b2507261ba9056838f121c289848882cf4c440b381918e5a1c9c6024167a6222e5c38f8b9882bb2094012413f87720eec3e2413d969e2f643618bfa823b172443e4113817a2f2a084c4b9096a3b3a083c22b04f503fe1a69004819f3b3c76984b51da10326893828c818f1ac489d400d801a214a061c00d10b102560068856812300340e8408b801a13f2009c00d002502260068b7280f7003409e406f801a030a030c00d02250176006841880b700340834059801a20b201ec00d079500ee00683c4804f0034013403580ba432a018c04f1d6d00be29181ce804719cc352401f8aba36a200ccf5d00323dec1088de88033087c1098db280230d8c011400d805e006414182810b7a16dc2d781dd0022170400f803b0e9a237403d800d016e00d4018808b256e225a018cc3300620ebc119403580f6077445588ad112200d4458400d805e006401d85c10b5e16f414085b70e9a23741bc826903ba076c71d8e39001a083c45c403b91ba00bc00c828307460674008801f007602dc451803080770e8c0ce81dd00220de494890030a621a7465081cf0422))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125633484948bb317644e389e30e5627a22ecc5d90e3a1c944e245d993821c844f0413f8f561ee409f45d786ea1b7a1ecc38f07b2491a2e9c81d17b9167e2cf8a228ba3287c38f8a1c8b9f07dc77045cb94421c7c51145c9864a455219ec33d13f603ec50645ad846216b22e3cf6f16b11706524867314d916f6040831702e916962d28a828b6f2c0c3938ae68b0b2c0c3918afe8ab7156c2c245af96061c7c58045ad874a415a012c025063a41ea2d4ca2f03ca28ea2d2c72314f9072692a870306f2066c1cf81c9033e45d22cfc723143516762ad8a228b372ccc3918b368b2f2c043948afe8b0b300c3948c048ab71c8c38f8c00827f0c5c09f454184521c3229ac9e309f22f820aec3ab02b907261cf81c8849712cc1254443888619d2075c46301d5078610e81e083b30dbc0ec4521843a4762289c5470b090c8e10e832283e70e341c8838f1499028605080268097118c144404783e6012c023867a8a1b0e7c36f420989f20822258c1f71dfd118e231827d096113f64f3872313bd13364f2871f13cd12c62318283224e15f4233843d0962133486980cd041602ec72144cd8506024c2668d8c89cb2f2c59986731805135626a8b3689b702ec05e8b1c89ab1c7c59a447188e2139a267c44d163a02f452444cd895e020c5d687291765131e5e9871f17a112f61c1871f13ca13e45f144b1966a1ca459944af93be1ca44f244ad97c61ca45ee44a7817e28aa24ac667135112262358676890f148c856447188e21bd2240c46b08fe11e4046447f808600fc254447980ca01a4903446f8eea0f9c18242f9817611e2107c20f017611ba107ca71017e29320b5c16b05f106f60de820f042e4c52107ceed041e3c020b5c7290e462b4a0aac1551ace361c0b58d8e88f302f458f419f833e1e2a23bc0bb017e262208bc569022e21d2237c0bd1641118e2be912702cd113605f80bb14d9112e2be81668893104c2038dc48887110c397872d18011106220872f0e4e300a221cb950e522e5a220cb990e462e5221fc46b09c201cc85342c185824a2216ec2dd150102c60a0857b0162421a21ec45b086f117c2318b9c845b010c026818c815f08b4057802688632c7c05e8a4a87bb2cf45cb86c317110f062929186877f0a54184422d845a009a1dbd20d077d08b611691468707279c27c8be485cf2ee427c89ce85bb29cc3618a5284172a043948a7c830f2a0c38f8a8081d7071c14183c880b704ac1e492b102560f24075837b23c2495402d820b07ba10640c383b307420b9a105c1c7001103ae09583c9256204ac93b92550ac20f24809819b06f61c0c1ee9243222a178c05282dd06620e7c0e3800924a6164c3c6915b109a43c4859927101d61acc105830885cf2bdc2ca800105ce29d45948229135620f45e141f58b7216c43794121802e002c09041c797da1c8c5f9405b80b602b609592b10791016e09583c9011607d402d83c124a60eda02dc12b0e0615841e483a3218649dc809837b015a10c48db805b0766071c29a41f583ea0e0c5f4443182560f24045850f0012494c0fa89d31e650f76905812a879304ac1e483dd0aa6196c38784650b2616442979219086a01242e74427817a1dc220cd2530b25105618d80f70ca10f7e054851c87bb2fb45c5872517e50f667ec836306364a821bfc3a906fd0f265f58b8b0e4e2fca1c1c45d17790c0e335907285cf2fbc8fd8b6a85530334725402d826e0404016412b97e20aa41e4812a847b010c0ca412b825608f4154830303b60b9c1418a7507061ddc95f8af682570aa409583c985020c0a095c23d05520f6450a812b057249641e186db07910f660458a148797119490c42a985522e2a1e4c0cd05ce392a1e1c3c316990f16059901487871b0c5ea43c18abe405434b90c3015a040403d81ca877f273421e42e785ce291405f8a66877748ec1dcd0cd24dd08f611e8bea876f19fc1e08f38825704ac5f843b581260b12095c2a902550af6382904881872db40968a74815715540554079818601e2095c9d5057a2e2c18182810255090e89a814e8257090c18181db142a0dcc2a6828314ea2bdc594928f01521da47ec812a85db03341e0867f05da29d21c1cbc916561b4c5e1412b817604ac55f80810d990cf607b80f9168d0af615e8b8b06060a0405a8a7517e62ca45e0802315ed0c0e5f6871d17e50bb672482e7817602f458c42e39ff62f2215ec24301162e2a154c72117e50a5e0378ac084ef028c2ad424f85220b8a121cbeb047a2fc20fac45b03e908f638f8bf2841b02043fc4209825a194a0fdc0bb073213aa0fac463177d079e91f827900e23a320eec57907460dec1df86310575076e2a884651a2d00361d1857b001a18520eac733098d02ce05680b3004d030e4bb80c30e3e25dc06181d512e24ac4391896883ab25dc06187271251074e2bd86150746403492a800d801a073a0e5c3a900de072a0e3c3a306f2066c911920b25620934143836101d601ba048c379074602420e1c0430bc9068e034912a805f0e8c01790c28187030c4b1413f83ee0b9a061c1dd027e25740e181a3027e090c12780c3076e0ee449d88a9041a0de44a780bd23fa33bc48d812f23c2223a0e1c13f01860824278893a8347082409f81a30ade070c0e381d3025e223a0e9c24f027e068c0e1856f038e04cc48d839f024e) (ReplayFast.packedGroup 6 0x4ac42e582830b5e04ec26341bf9cfa38cc25d8e7081bf02f406f8ecb037d0e5e73c821d1cc90e569758fd90f9a2344567424f861e093a0d8d07d23d606c219bcb7d0e462dda170c36903ca0c74158416b86e61bfc097819708d203e499c8ff10ed23f643fa85f902d6430215bc4ef090909960fb8264844f089c5cc4297890a2e22149c72715a109de148830f04c901ee148807a82070c9c0814265872a0b8211cc56b0471089e25985c684170e4c34a41cb8a96497a0a0c4ed080104e6220826480970a7c02540a7a0e247dc91a907d014d041609c8104826f4bb43e640f3879a2992058c50708d615ec0a084e32152184c0ce87030eae105c01e855701620ce414983430e2101ee1878396805b1a5c0168137052e01ea016c3a90396073c080802d0a5a03ca104c45f1445076629e853a83770ee496d416b8376111c25f4103852a486c0b5810283433e1425d8f8e82d706842d6412d80023af425d8f24822f05ac096829f022e15f4893827f088505ae096829f04fa045a096c12d260a15f40b38471025b10dc14f81170afa04b41058443095e165c2b483a102d610f404085d7099a0e5439a8209267a1ddc25680bd0eaa46dc9378a0a825b11042ae83810e260494323829f022e09dc40e843707420ecc16185d706160adc38181d90b3e089c19b83610f9204b227cc723179509de40e8276899b2ddc3948b7a825b13f42d28abb10d204b454f414da0760532239cf970bba11cc2cc85a2897b0fe47d644b180e2437221bc29f022e10dc2be93050502059a22dc5fd13cd10de22d8565053e045c25e827d09fa156c2c284f50962167c2a3926f0eaa2084289862b086d12f62be863d088511c614f8281022d116e14f81170cea0a040e3855b0cea0dd414f81170e06157430a871306ea0ea40ce90ef076507662cf81d90b09114623884e2877708c48a341178cea045c27e92b109990e0e5c891010a6d045e33a83750a1a045a173c3750a19045e0258191001a19d408b84b302a204bc06680bb1c59045e0c392b10b49012e025811705ce4ac409542e7838e045e08b869100960644173846322b24ac42b485cb077616ba173c4630ad24564173923b0b2e1ddc3aa926f0b390b9e1ba8655024a08a4328859e822f045c348427789fa13e41c1872317b9045e0258191022e064422892b108b60b9c2a3858104ed116e95884630b0616bc263813b04ef221413b85ca88a3118c958845b05ce15142a1864115e611445f3445ba56212f2173c56924763f6440f92b10c56131a08bc46305ce165c263856924761ddc3aa926f1356045c8db85d085cf195440e82e6822f26ac011845b0d0e14d408b42e781760e642b4923b0ef61eb483984fd05ce1a642c081fb0afd0b9e173802307051a662b4923b1fb2207c08b862b18b911461cd867308a11a46025800d0b4a0034958818680971a440254695845248ba104c54304111a46982844a8d0f15142a18bde8c8315142a18bba8097012c1e4459b8c822c4a0c8cb0503221a1c2cd468f8fce198a0c8c191260a2c4c3968b34832315f41449127088500360c8800d0b350646006868703211a2e3748b0c8d0f4ac426a4191801a064458946838b66275a340cb550dd22ce233ec17d030600ba329c1911679003600686530cef2d543918b508ca700340c8863725622cf231bcb550e3e2d4a2b3d31b1d19145622d8bca88a308a42b380bf08b641cc22887af0a2a1fdc315400d801a064433b857d0ca60df431b81668ca7194c2db813b1709194e329867787464902329c57d02ce495c503445f8dd2280a006c45f001a19d2258c3a3058500361ba800d25f6194c2cf400d8cee172c1ba857d236e00349488325097a143c01c81e709622df233bc71f14421c7c1ba800d252204ac192824b16f519d631e844a8cdb08a4336400d8abe430c00681b48ca702d4143453b8a76276a22fc65308bd19b637481e28ca704ec32986558702449c97d85848ca704ec2ad857d02ce18c614185ae88bf2f4c39184c70702449c09292fb15fe191c318424988be0922328c64703b1193659b8b2904962c32325d0df17a519063938b36832306443938b54832306441d5863d870218de97d84408c6b1c9c511463184520762315c45b0f4118a614883930d3518962838b5e88733ba491a84388c17086472742e182660b8494e4449827236c2110c4010c15085e1a28bf681e70d14079400f801e002c0ab42158c4a085410b82211b6508567bd82151bd1100620084490bcd1006200840d081e3722312cf931b7e08647b846219d2e3a2c0b18d668c1f376c7af83fb1b9d182e6e38dd880e701cc0a745178016046a24bc34511ad041614c810524210fae54a829115390abe5988b7503ee2b1a155cbfd0b2a262c00042a1802e002c24b41a787160d941d687cf032e03dc14881a68473115c43241a78f661d540d381a505560abc28b823f04720a82088c3ab02222d3a023c3870ac2489c02343a783ca2a72156c3a707d504461568ac28207040c08880268c0b147c9a1447788ee26a405e89868c0725f409989808bfb1ba44dd45fb8e3a27922fcc56b24b5091696a824486270c4c4dd45f793ce1c844f242e585220b922fac6bd21a117c62ed89de8bcf3e7c7dd84091bb517864f389d5049626ea2eecf9708e622da0aec15d1385176e4e1872513cd)) (q (ReplayFast.packedGroup 6 0x1c945bb80eb14f90046541801116f9045e2598116816707cc01c8767004e0a4c059872115062f4c5da8ad10ade0e3c97140b383e600e4013826101662e145c083d7154e02142aa84b30db60f7413f8ae7036207947b191491b490a4e5408c05172e2f441ce839484c30984149872b0e42300a149cb950e3a2e62130cc01180a1c945cb4027874a066c1c3922124aa49dc88a92230202178c36e829b057a08c401384192166486a087c649246d042e8f9810102160e8402f9229109a1062059c50b021e155481880b30a5a40420f9c07b0072077e14081c683a30034561407b836601ea082c00d15f103ae18682e480131ae400440c1801a29da01cc03903a2496458281d124b200e4075808b06f2294c5aa8b4523c2030459c40eb83a2496401c80eb2506077a075c1d103e600e492c81df16aa2d4c08280ea842f1654340800083e7074492c8039042e4a0c0f9421783a2496401c81f3016a2d4c80692230146191c52992db0eee1e7c9128adc83e7496459e41df83a2496401c8b3c83a300e40ccc1910137003404d4191801a2d3a01cc039032202d40458199051106ce3848166832300340e381910e1200e414f84b302ce0a0c94883790572226c194867d0db604f40e981e70f4e37d47bf931f1ed9064601c807b032206662328204832301ec01c808b03bd04162aa8579033648848068205222a2e34911407b801a2fec36281c6807301ec01c81050e422a0a082c19100f607cc01c856f020a142c87d80a3033202ec0e88770820b04140ccc721166d041614f87090db602ec390810517c9064601c870900f60eac0b341058d860aa203dc105057206445398039020a0ae40c8837900f60a7c38486db019a1b0c14187a7099e16a472e4191820a0de48f082b903222c945dc8be501822da20c8c039020a0ae414f87090db61b0c06684db1c950416531819100f600e4384829f0332142c2aa810f206214b484286fd0166089c00040b3a1f606cc08781050166050c0c68067042d066658980390e120a7c1ee86db01760aa20c8c07b048a003453b800d05720a7c01c87090db604f4141832f04b200345968379053e12cc2ca81d30f4e06447b68199001a0a4a12cc00d017a02ec58d4219801a2cb20e9c00d137106661cc819906da1bfc09982910dd24a747eb87770ef61de439b87ad0f720984175407b80f600e4599871d166d01ee03d8a7d00721c74541407b838e077c03d8379180647845bb80c1179501ee01c80b523ce028c15c807b0e3a2f9203dc6c30a92150438e8b02807300e403d8b34807301ec540803900f60d8c0e98319159d074e1c68fdb25b501ee362803900f6074c3928c0083a7301403dc039038e0e1c8f283ab04b2488a01cc1d300724ac459a821903a600e4958837923c20abc52f8a6f0ce601ec51842af86f247841cd870103320be41418b7b01820a4494e91f115dd0a5e09986e91c6d0a4e1d38ade8073074c10c829f038e0a5c59a829f0432074c0e38297016a0de48f080cd0cfe0a4c1578a7f147a00e452f8c590c390abe149839b05f23f5c5b28ae316f20c0c3d78b5d0f9608e214bc55f21860ae4259805f248a494c20c80cd02f649c42ca83e300960a5c3458000852f12cc2ca80bb037e00043748b6308ba2dda149c6690ce62f3213bc00d17b1092611481e2848b00345c7421983a6301480a855f21860ae414f84b3256204e402f924524a610648ad80cd041e165493883e3037e086422e8459176108665e784611741074e5cb80b50d8a0a220e3c00d001106ee0068b928323003453d8b31055e2b1c5ba80bb04ed061e0068bfa827300345fe412584fa2b7208bc22704e9044e2878e9681d71c945a8404b8496297201cc0391495011e2188039817e02ec537400d801a15f409c8047260a003401c8652808f112c006c04b008e0dd400685a50fb6045a025c04700961954006843d001a011c025811724ae167c37580bd001a13e45e9404b801a156a023c00d007219da006d2b10072011c140800d030d011e3188039008e045c1408191009606ec8ac85ca808f18dc01cc57d007204e40758039053e15f427e855b06f6449c2ae85850e2604942cf8047022616940e990c3038e127c2e184f510b5044e01c80eb09fa170c10c8723073a145401c8569022613aa10cc0390ab603ac89385850b8613f404081250b3e0dec2ae87130d7a086421780a30cf603d417087b70ea64b2c5e942198072156c89385850b86079414f81250b3e011c92985151dd103ae0758219007209149058584848b00e4075837b0432478419b900d0146495407a92230c8e48dc2e142198072167c092c0eb06f600e42e18039024a449c32385850152091493740eb8ab600e601c8219049216dc23180eb0d7e197435c86bd244615641dc8297056e1c9c5f2424980720a4c01c82190d8a0ee4937876d0f6a1dbc3d187530152007c35e81e521a20c641248b80843315f40b38039850200e209dcd9f097235d476482191d8d00e609d912700710a5e5978297140d00e601c844a827700e42cd80390afa059c36280390b6e0ee409d8bd30e4e2e121dcc635140d0a4e1498aa68413082450a432f86f2478201cd2b1065e00e426a432f816a0ee201cc3b92562405405185af0072131c1b481e50ce24b9419743cd80462ada0dbd07d23d606da1dcd2b109aa) (ReplayFast.packedGroup 6 0x4f4059928507ba119409280b3027a2d1423289b1036227fc5a980b3027a05ac0ed82dc82d7164c2768b4b0a9215cc0b583c30aa248720d8c0b316a604f42aa921d16aa0f0c5a9813d03b60b745a2856d169613cc2a48bff017a05ac3bd89ff0ea60adc040852a824b2d1409e8b53036204942aa8011249e0f0a0d8c459168104960d889ff16aa0b745a584e9017a1ddc7218755019a349409241b1827a15e45a58b5303620ea42ea8889039e2d141e180b9024e076c5a88b41044e199c5aa41b1827a2d2c5a98b05036245f486992d701720f0c09381db16a22d0412f8b4483634a141ee41ab96a230043618bdc830f14240c6414788c607dc18640b1828e02c420c4117822e10c41b38386822f0d8c1b583948163061c17f92b10216061c89382ff030e06c417f818701624ac404d8117090e12441d687cd1fb20cb400f91ed020a06ac1d392eb063102c604d92b1016206c40859127093e124408b8105075a1f3c3aa82771a4a0882058c1b12562026c248810b0cb602c4196849f03a616547a78cfb19f2449c08b80c5075a3d843e68105021e08fc11d8e170f824acc1f580851b8106c69588244822f045c1ca836b0861069e12c80c0828f061c0a386c505fd051e0c385010136449c0c88147034e118c20080a9093e0aea0d3c221028e0c6c0d38104828f026c22f83db072a10c41b480a90362051a280c18725620bfa27fd2b1030d12f6651845a87eb13fc1fa84bd0a0237422a2cc0323f62dda2a1c52b159d1506541871d150114ee3708a208a6b16ac981452b95761b0c54b45278e060982156cb5101ee0ab21cdc6930d1a37c21c6cbb30e422ed2181c58909950b96896858e83770b94181839b03750b961c8838d05c9145607c8436827f04fc10544c788f6131a289ca7904ed143e3b582768a1b14346b08e6304223962286c50d1aba084c6ad450d843e182a280c3f507ee378214ecee91ee60a746d643f589fe12f420683f51ba512f6208840f097913fe3078f5f08260ff47d444fd8e4a288a27cd0f9105d08e611c8bac89eb3d0c6ca81631d8513c6292918082db05b4553410982123e2a277d12704c113ae25a84b71dbd0cfe1a192fc81a30cfc44a84ff01a10c5618f831716b105b618f8315153d057e0b68ebe82b718840af815b02d23afa0afcd8f02be35ca271cb1d0cce2cda26acad1157a092c54f4415a3662fe4188433f912a0cfc20283ed1ba50cfe6e483f91f310c462f28fe70e210b8e2938b3e85ab045431242c781ee3fc215dc36708290ab65a880fb14210aae2bb850905750a3e334864a84bf19ac11342398e4a2ed2113c227101608e20e0c4f3063603ec0e042478aee0c4210cc28104fa07d657f81b596061c7458041af804e0c3c0c841a5834a04120d5cee3034b07940c8419f86de06ac1234149a3c20ca41a282ac828f03dc5c184d481df038c7e881a4814f1b6419d919c813304bc0988a5a8123191c29583490e2e30940288c2c811702a4171406f86b2001c16340138026022c022c1c705020862009c25f002618541d1857b039e0244869837903361e6495692d1013a06bc0da86fb0a520ad41d94013802603ba017c6e90ce6078c19f8e608027004c14080130506022c02d8011028e3a341d181cf0a46404c04c80cb00da198c01781210ace14c405c8379033601141479291014e04e4380841903a206441758219020a02040f283690ce60e6c1148c130d3d01161b0830903ea08d2009c0b5050e051c74683a3039e148c8098099005e0114037826d0025051e0a38149078903be04582aa80270e8c1bc819b033e0b540e780ef00260d8429490c2833f0e8c1bc85230a62067c86144d5852203dc7094111848a026c08844cd97224252263c40710221f4a094cf3f096e3ca2006c00d02510446006811087d700341f542ab801a0aaa09ec00d027912be0068a0e895b0034365449f801a3612248c00d1b35121e00692ba890b00344cf4471801a1402231c00d1401117e0068b56889700344e84447801a27aa221c00d14a111060068ada887b00344d74437801a2d22218c00d167510be0068982883300344ec4401801a2b7a1edc00d15c90ef600689948773003454443a7801a28b21cac00d14090e1e00689fc866f00344f8432f801a2eda18cc00d15650c3600689f68607003458842ff801a2fd217cc00d16850bae0068bc485cb003459842e1801a2bf215ec36f10f50ade94391e6855f2b3c564872b154d0aa61b3911d26750a4e04f8490844f15ac23484f107ae12fa110c00d142d085e0068adf0dd22bd20f9d1e3205a4524562818c80430f6c010800083ab196c00f848705e24862085c01100b6042c03d4141844205040ea85e7080a3e8a0eac4111f3906c60068ae50e2a2cea08bc00d2411043e0068baa821714241de40eb8506071a01cc5550022481402d4009801a0022013c00d16e100468ac803903e6009c0858281002202ce5a98b550e3a2d42013c01101664a1401c81f3002212cc01382168167004459e402d82ee0bfa008c1f300720044140837923ce47cc08591e104fa028c07a802d04962dec38e8b76805b30146018b7d1606043c5684011807202cc08b802d036200443908a8101d62dea0d8cb59044e298c5cc8b85170204cc2b780bd07ae11648fe88430a3e075208bc0b30d8a00e401681170022))) (q (q (ReplayFast.packedGroup 6 0xac49258400832f0a7c09e4147853e12b42af8379057206dc36d813d1999009e0e882810026079c0138197028e3272013c00d21a6074427f819906da1bfc0228283004e100410b8393052248cc12740278026074417084ff03320db437f80450502009c0a3846307260a441878fe123961e5c3ce87a9044619c4069820a804f066427f836d008a1bfc17080a904821e747f0802685c30cb40e84217842e0b820a4c281029100361838093001a004c0228281018202ec0668d58866f024c1838d86801b0744006832d833207941418104801b13fc0cc836d053e0114141800d10da3ba419680931b05031605480c4865b03641968337018a0ee2196c081090a10bc062c67125aa4a3a006c199053e13fc14186a901260c1c6c180c523da47ac00687c31add0c1e042808307790b960d98a390ce61ebc3e5832c81b7140c3bb875504ce0a0c14082e50102036c140826713f1036e2818ad90ef61d4c3bb8755037202a4947804701b50b9654889ef251e2a1a133c2810022099c05a42a5810635ca133c12f23e603d42ba839d0c9a0e7c914830b02de0204547423b8502076c267830d150617047244023956a2a2c547802315a1073e1418015050241841c38665061a073c267866f0a1a2ad45458a8f0d4a28ba0e7c1cf05060a040ed92b1150228bc51d89ed099e02143fc41cf848e073614081b92562136c066828308ca164c721850b039a0b9c194886d0db638f471c8e4b054a02ca0e6c4db0256165432680010732082495283fb0eee2f4495f8aec83530ddc8f041838d7a3f742a1417d83521034204800502fa06248a4889b030600840944183800a062444d9149081218e40be82e503520014204817d25ae0ca403b8bed14ea2db41338bc082532fb42018abc800b10240d4817d000a07340e792e6800b18e411d81a902fa06240c1852701e632bc74c8f3f0782001453a8129080e0c1c00043c181e629cc23e847b1e920f8478f42f58782481211dc415008642c40c4817d081e452420483c9004206e47fe828b081e1024851859505ea08ea20ac415081218e220ac40f0312104e8a4841188223ca479f83a71e3d104620883dd07fa3c62208cf2707863c72207c1a9081b05f40c4840ba40a0f9e29283c107ce187a204c1a9031211942c944079e7e12e47604405897237ea002c577000a481a0e7c17d035215e40e783a90f3207320efc0c1071e077c1d6412982523b0211dc27b04560a320efc7cd1fb2077a0d4c1a9065209140e88327032201dc09c839111a21f343e88fd90ea608ec1fd82ea8477038405c926d0182077e97582ea835308ec19580eb22ce06a401381d103be011495585ce83530cac0d4410f8812043a201c623021d0ffe205810e87fb101c0874085810a043a03fc07f021d0fee22c810e87f3115c08743f788c2043a1fac405021d0fce201810e87e3103c08743ef89ee043a1f6c3ff021d0fae1fe810e87bb0fec08743db87f2043a1ebc3f7021d0f1e1f9810e87870fc408743a787de043a1cdc3ed021d0e56209810e871b10440874313881a043a06fc57301bd0b9618982e4829f14140a7416b864a05aa1c3c6a109f10e061c08414835f0a7c0d7402582b20092037c34b00dd0dce2ef8fe884bf097c915436997a61c845e84363a2924a9c0a04059802e145a002c54f0aee00142358fdd0c2612a4813800b00b10cb6229851b089d0c6e27d810e86330f24921812a862713ac76c84bb1f8d0086010862685cb3b547d684b91f6d0b4e16982e50d121e6c6f480d31c450b966f58e8701a63892169c39b0d1a1a4c74480d31c4d08ce11984a7144d08ce05d80bd1519078e2bb82e48107020c08740b5816a11944ef91e7016a10b48a791cc816b155490e80b505a6178205ac9e7139e078c05a8555046626ec17385fb132e1d044d8845d24a64aba119c0b51341078e4e789df016a004c2aa8281046611dc02d8313137e26744d3822908b6078a18ac86b021d0c4e05a837905ce1e9c009828108ee033418989a3133226d40f28e388627004c4c680b5050226b401189a0861b0a0406640758c2e01d42bb901e85df49c481342dd81f22e22147c4e5051e138a0a0c141021d0b5e531872515050ade993816c84e32d4418d8b9484bf154c04d4259800e46cc11fc41b0ead06ce1eb810e81631a140d980b08477026c196416d82da0c5418989c282db05b44cb4087810e043a11cc3550d7508d61fa810e81a30344087422788e6043a0fbc4c50a32130a0eeceb5008906a607581a5834a07420a7c57708d642248288488826f09c480340ab851602ac146410f976a043c09b8b80821f2ed40a78bad021e2824009828114ca2e7c58b9201099e13a4339877b0f5a41cc05a8ae8821f053c5d6810f05062ba2087c1dd17660dcc2a6810f029e2eb40548b9f03b62ed453281a9219a13a20eec14f25622eb20a7cbb5021e053c5d981b114ca0e748938ae9173e147405180a923ce28220a7c71d176904de392839103ba2994556814f11a204dc5cf41dd821e08e41c685790aa616ea0a7c3ab175a2d0498283c681fb36d425c8d76803b0bcc177814f06c2007411a400d801a10bc21e80fd089500360068515070d074e8d9926a836315e40ce85530e064b5c0ee82d7229e164420e830280b33f9c02c8417091d05ae14a839f0d1d04961ba85c88167) (ReplayFast.packedGroup 6 0x12840e640ab892646f203dc013015601ea118c6c502cd02ae1028465002602aa114c229046104ce099810f07d63c6211ec2d9000108ee0bf801b212d018e30086b100c508c61188fa08467135c8ff42319f560f1c6ee422b9b120f6c78c422984520e6c1ed8dca84533e6c1fa8dd4844736241f98d90842f3a5474c838d1acd083e10b820f07ea0fcc6de42179f0236ec1ff8f8c841f36dc1c68f82841b0fd478f420b903a2f92103d1ff2272478c8034203995a329c087814883ef3b246bf82111d9907ae1d284a1247a41aa0f3d149035d07962ca80010dca036e06d8abc83b70fb46c6410d821a36320eccd8f07ba362a0a4cd910292363a0e8c2dd140d073e04d8509028a0c9c1f38192839b198c1f485b4837f148c29281be835f06bc0e68f1f07363ca20e6c3f307ae3c620dfd06509c106de0d983ef03ed06be7928f1b07863cd2045c0030116273a0d3c55107c9022e0d381c7016a277c1fc819913ce26344c289a1017a022a0d3c1c713be06c48e64199a24e066413e81728333033423b867f13ce392424a84e4828f024c0a341978ae202f481484e882e717dc4e1416f87de06cc6e8416b87f6373a0b1cd53062635520a4c3fd1b11051e31c80ce827f2e1405e8a62827b04f47358e73078639fa09ec13d1cd20ff473a413d874e0f7473641339b160e9c6c440118022016a086cf3507fe3c6a067c0cf0219046672083ed1c8904366c48d910786362a084c3fb03663c9205bc231045602da036d13100d90406208804d0479036e1748a9e819f033c78f83c71e51033e1f683ff1e31032e70483ed1c1d03162788577067102ee2bb875680d70334065806b25ad01b6250830480c700d416f885e808f002c1e9402f8e3a2b42013cded1f820f6c7da402394c21c7452f401d819e00747c384bb1f21007625b8108802b361c78781631d71000e00684650aa200542c88023000602f405d800d25620a042bb8b2101b604aa00ac003003a00340ed828108ed000e0068247256204ac0178023003a000c006846503b60a0c14080c502020e7c031829506ea0c940ec8015008e009c03682a1024a0b242529018802b00bc141828102d60054140816b0cc6080c29b832506ea0e7c0068283052a11942a881d908760a5432c91012589018e4d989a512fe018c4cd4101818a008c958812b005e007400681db05060a040a8932f0266180c4de89a700c62672062d2b10256008c097800d03b60a04997802f003a003423281db05060a04036859305c6033480c91291b4101b600d8015048500be011801d001a11940ed92b1016a47cc07a830d048e164c09584ed025e00bc8608e2d0ef20544029839f12be05ca017d2b1001a091c095802303b60a0405d8267041d008e011800d03b60a042674023803a000c006846503b64ac41418281004602d48f9830d048e0b8c095802700da48a41cf8151018a04640178a33021a2982017c101144a00bc51b4119947e289c086c1310711040607a82290202293c52b8119243e28e453986bd259e1ea2080c1310dd2092409f8a2a818b2a145378a4b147a19b452f406d801a000c0ed806d05ce294a036c3af001a008c23287bd23ce47cc0cd801d05060a0419882b50c8608ea011c00d03b6007495882830045011e0a8801b10e60432017ca35062e00ba011ca81131a28ec4f6820d145d0076001800d08ca076c2a892b105060a04902859305c604ac066850b004e01b400e84cf008e292451d802314d9011e5198a7114aa0fec195921f099a0e5a00ec00d0aa20072013d1711ca6096c80c402384520fec1724003801a15440628003003b481401c81cc80070314141800d08ca0a7c43681db25620a04013830b048e164c095806d028e13b400180b523e604bc86080f5148d000e006855108ca009c2c8853305020a0c0ed80c5053e21b4123806d019a4ac409582e30f7a0ec400184350876005400e81cf0d5900760a3829f0662177c95390d90c5a16c400e81bf07f6008c0f28aec8007024c1408283001a076c0628465053e21b4123806d028e0334353800301a210cc6d040038126000c2868022804f03149588101025615bc09e8047001a0a0c140802303ca2b644d08399004e0e7c0979229058e27d20a3c0bb046602f40f28ad4827b0034123800d08ca0a0c14f886d027901b6066806c827b003423281db061a01b2080c24700190316141800d08ca0a7c43681db0502091c06685a900db3ba41538d8301ae38e2023c00d03b64ac45408281256200340ed8047019a0a0c232829f10da38e458081e515220f3456940638a9a42dc9314027804e0c74187899c804f15bc05d8399004e267409782c7010205bc8fa89f4804f0a44132400d850601140068229020900360e882e1001a066414f84ff008a4ac41418281004e05240cb806d0abe0ae4861810101821b6c09e83c50176021472e80631b4901b6141810505020a0c27f8199053e074400680270292065c170836d008a031422380bb019a38e2013c1d105c2003427f8199053e4ac41418281004e051c0368197a2ce48d40f591ed0f3202140d38d6480db0a0c958804509fe066417081d105020a7c0cb92ab04f201b4103801522821a0c21c86a9010a4b0c6d1419786da065c0628220832f173c2004147808a051c1b686ff0abe0ae4861901501ea028c0cb81af0c52)) (q (ReplayFast.packedGroup 6 0x205a16accb305460b242508f750dce40d484191391cf63b5c7a78fc304c60b7c4d682071375011e816804707c50b260ef822104b640b4023c5a7008d0a8e0d5824108360a8c11e84c9002f40b41f1801720d10b1e1638dd707ba37ba163c3eb072a3eda098cfb902623f32161c1b3139d0b0619a83bf06650ad61b48b8485470774120848b0479052640e8260821f052408783ff072a3c7211ec53f037601be1a5806e807f00fc134421d9bce3f1c1f68fb083c7006c71f410f82923cfc0878f1e83c3076479f84b51e5107660ec839507da3c9a0dec24303ba1202047c065001e023a0c7c6390d56071a0bbc1df027b090c0c381ba8203133c09e4069819a0a3c2678e2b1cce396c1918e8680cf3dec74282631f9101060ef80670082071a033c06703be0194034800505821042020c06702fa077c0ac808f007e063c02081011d523a9c755910b07fa3ab2080c4b302023c242638f0e8203040426f8f0a82033c4488581e28083077c0be808f007e063c002804100ce12cc0ac810121fe137c88581770586078410e81bd18f21e1c4098f3f08f611c210ec2a3098e08744db87870f7e3bfc15a800083c30b0c78f8f1d03c208f477c42c39d323a5c1fe8e9082ef05dc7508ea507fa3a8a0bbcee51dda131c7754101a33e05f40ef810080cf090c0ef806708f24572033d1b303fa3b9c03381fd02fa3c2a033c37303fa3ca40ef804302fa4b8410e81fd02ee457400280671d76464477d4037806e14820fec04322bd03ae2b980ea80f301e43c781fc8583139c303824308a10ae616b8a7c856b0b64190400d9cbe0032062c0c5001900e601c800c85630f2c00640bb817600320d3c1a70019060e0c1800c80d701ac006407580ea0032155d0190019053e0a7800c854f17ac00641e383c60032150c303001906c60d8800c85234874006428385c60032140c37f001909fe2ff800c840b08140064279908a003204ac095001909de308800c84df3f740064267a5ae003202fc05f001909968be800c84bf40c4006425ba52a0032127d14f00190936909800c849347bc00642478ece0032122d0890019090e2bb800c8483161c00642318a0a0032110c50b0019077e284800c83bb153c00641cf8af200320e4c4650019071e2c9800c837f164400641bb8b1e00320d6c58b001906ae2c4800c834b155400641918aa600320c3c551001905862ba8573178505762d383d282630f5c1f68dde822f30143748b7a822300341be825f24260b0205ac00d0a6214a42c7806f80de0d4c05a83b3217e304205ac00d08ca149a037c00d00de14a405a92050a16044429386ed23c2021438186db0a86036c6a641118e06000c0428880816b0034381808308ca473a059c53b016501be006846500de0d4c3818527248204448e7406f816a203c85f806e816b02d40038359002e42fc03782c9030a12740d640b5801a00e408b800d0e0602d208bc00d0072024c08840b5816a05ca088c083182104163de800c804b00940ae409ba41609fc13e8260801b071c00681050136044419a8336820b026c082410b83660f22082c105048a042c08b811103bd030604183f701c500f600180450272004c01e91e723e6030405a81870256057c09780931ae603a40398160804704c40118098830f00f40608003008a479c2aa819b012618e46c88c110aee05840c3858d1b1a13241f990e51b11061e608841f085646bc0a44161812618e46c881471b1610ac1eb8d8c82bf000c09c80130267150453e40c1807200f2022c013202a028c0af8003008a030417f83990265057e04180390169051603b801502c2057a09cc003038e00e4911900d085a164c9058139028a0e840098167851e19fc06684cf1c9105161618331245104e692a856106f21c4c24e8003038e00e480692230bc61c0c0cd82e703921b748ad828706aa09bc12686b3026d04ce28e82ea81d70fec21340b18106347a02ec543080606aa002c05d000a02c48f78467003e00f40b340b180ba051407580b10a1200e490282f5030e064c0df81cf0de22b1481340eb80ba05140c880b18376119a02ed21500ba059c002801f038d017690a803d81d604e2004d105031500160a281dd007a0c9c1948005038e02c4283818d094a128c8e18167001201740d28eea80bb04cc02e9199029101761ca83f1021e3c6c3648f1e807b077411881dd028a141c110877509ce481c37786f10a4614bc0e38243007a090402e83470c8a18bc0c9422183ba051424b83050dde1bc42838221240e148c12082438a0e1bbc16a906d0d8e1042120c80900ba071a110c1450a0e11bc0c941dda3de077419382ab0db507760ee850921c50776284814508150646284840a8273000c0ee4105838e000c08881c70462059c40e85590322002409c807b0442091408281a5072202a480e87cf003e1e7c3d985f48463071c0ddc00d0161044e279854b01f211a42b6812f0a061ddc3bc87fd00a61cf42418171078e12fa07dc08b02e502c604d81910376106413b80b10376026c12080fb0462047c93983c909e6044a0ddc2450136042c08b8243032204440dd850f0441090e09c82450136042c08b8221072204441d687cf0eaa09fc28984371a4a1102120c09b0462045c1108111048a12bc1d687cd0f9e3f643aa824125d60be453c832e848329cc53c8442839b) (ReplayFast.packedGroup 6 0x3dda01ac1cf0069012606b92a7009100de0e38003044200dc06b83c9030e06fc0ea8109056900de01b80d7254d00de01b81c70093035c16480f2806f071c11080d702b206bc0248fe707a646cc29a800100fe3cbc7928f291dce031c0c4817f030a3c2c0728e9305b600da03fc1c7035e061c06b822100920f4c29a80011fce10cc18c84bb01ca06040bf817b00fe031c10b8f351e7604746c640d78486077c12f40d581aa035c0b140f1818e03c2090c1df05924a9c02b410d80062e12083c46d0d664432063c0c707b60e3479440f3a292015e0868057044503c679281db1e6900ce045803281db32bc65383c307fe32a48a48c0e804700cc01182a481cb3aec76083d71d7903666b58d6d07ba35a204bcd7d1af20ff46bf40898462043a011c12f004501fe044807f1f0a0e347c4407f87da0f6c7c64027812e039c0c0801f00fe40d40729129236603b416680d90bca003401340d9848e46cc024879301b2017c01340d9879203640c3828301e210ea076c1870506091c1788fe708761e4c07686db248a03c6893865b051903b68d98125052a0e041e480d9856a22040d9808501b1039e00f851081cb05ec28840d99aa2373c06a8d5e81a30a34083828a804f41fc2a180271e5e0fb46cb4097812e061c1484097830e0a0c04b807f003e03440a9883481a301fc082818109aa44a400f91b316de0b1403890dd0b66169c07883d30a7e073c007409780fe44a400f91b3030e012421982f108460f4c2d585a701e249d4082809701a243940e786f902a200340c0817b059a036425882c481b3150c06d813081a3007c1e99129236606741ab834925260544188864f00e2060416285431975025e00f83d32366077c2658357069231549498311059e01c419883b5030632ea03fd055206a0342031c71d17a1007e110807f003d015e086838d0419007e02b8003044208c40458093003e18e40a38d91206a099c0318d7280af0884049809700ae052204bc335004a361a02bc2210126007c6c482310392363402b83f3254e364203fc083010a265a00fc07f003e08840018096818f36441eb8d8a812f022c04980831b1a02461fd83f7179501fe110801f01161264049824100de072421488930c720064041809080f3365c0288d90803f007c033806f048212641108093039210a444986390032025c04840678482122c828401f89320774033800d003e095c389406780f208c41108067139a0cd4012807e812f0abc04391ce80ff024c4408173012e0ed2033c2210126019c199816d110205cc15a808707f636ea033c3d10936126414a8067059e01fc3a19171000e0a2c96e8ff50a7a411a03fd1710cbe01fa033c231079208841a180670462128484191e3077d025e2508089010e2202044cdbb1b720f5c6de407f83ba4b7415881be80f3088411883c921b618e424c801f00cf024c15a888102e606cc043816a80c704a409780f280af08ac1cd83f51b1500d60c381be803300d402a80190452015c7bb80491b263cdc1ed80d91c35015e01a8d9300ae0f6c1f58fbd0442020c0ee823105860c6202bc0191e55015601a801900aa37546ee83d71bd1015602a838d07b63eca02acfbf07da3eaa01ac0191b26467c01a403180de06ac120804d093610ac20d8899047a16ac01880ed03be11d201acf2b07da3d1a019c1c90bb100c602680ed1fa6485a00cc0190052364c1ff8f4680534a9c1218187233e06fa00cc03300c601543ba808901ca3dec0eb8057005201fc00c8215236600c401592dd04de3acc71183e323c61b9c89c91ff0bde3b7474280671e9e0b7c073809700f100a63ba8f7b1966031c164903521063b747a782df006a1e3c3c890370ec604d42598243099208c487590e523663acc7118f69219200a42e285a703d2409c14f8120826b031c65982a31f7e1b9c06b8e84818f1dd47bd818719663f141f88fbf083604d47a780c723c60c6425c8edc818f180465984b3048614fc26c8edd05be00d43c88763103643ac0638eb322963f2a072c0890066018c65992a72066002c7bb80bb08360912044c0331f4a467c0198fa50c120b44737805501ae3e82031cd3d1a1a177c04440558066372c6f486090bbe30a465992a720660b440058d6307a602ec20d84231bba03546ab40339966186c02a8dcb185200cc6f183131bba018c6f9914b1ade061c20d81350eea3d3c6d980e50966090c12c853f003213641ae8d8080c700cc6f183131bba30a465980631e9e04d60c3841b0465018e0198de306263774614861b1966061c20d87751b660394259824304b214fc00c84d900c63602072c31923c612e46c0403381ca08c48d98da30b9a134c6c084d11e9e132412184b31852186c65990e51aae1dd40198db3003200d43c7903703d20a7c0318df321760bba072ccb3094236cc1518ddd0dce358c81a9083227236047a78df105be098c2228b63040e2c7202acf2101060e341ca80551f7a0394373842b1d02034c70f40e5872a0e3402a8fbd1a6a32cc12182591ece087c11f87751ef210ac70f8243096634d46598187083614fc26b84d91e9e3b6c16f80350f221d8c87580d31d623a04026815d05a101561c68cb305460b2416a84b30462134426991b31e9e3b5c77492790eea01542e6821f1eea0b7c01a878f0f2240dc3b181e921d604d414f8eaf01ca)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c06882070752035401140498092015c2f691b322de007c13c40578eea07f437240498eea061c2108049002e041402b404983fa1dd4627829d0c8e310c2198d9f00ba1b9c024405d87e207f41898c270189015e0fe801f0a2246cc60a91ae80a3367c0fb84b91bde3df41088f6a80972df43928b5880632a9c3928ad0805b11749834017806a00240648009006a0982008c00d04c1002601a81770012004402b863903cd0046008802d02ee00d400b807702fe099c01881a9050d00c622a864d004e08942b78160804f29d40258a82802f00b412081ab0012009c1108177006a054c06784a10dce03b481a90832272005c1828001047a01ac2a2841f05a5002601a8639004e004401a92bd005a08840048429049e009c01b80690db6014400c842b002200d403883490062062c81a80cd00b901c60168221001210a41278027006e01a436d8051003210ac0088177006a0ecc8f083510062062c884903500b901a61ba81d280bb01e406580d3023101460168221001210a41278011006a05fc1b98fe92142099c06690f9051e01747a880511e99002601682212366009c00883ab006a05640c381bf0cfe073c004818506e601a2004c071005a0b24013800880e300b4164803502fe18e40784009801203c202bc63900ad017633f828f028d009e0168035002206041338166802305dc0088153074200b4110802700be093c1bd924124e20ecc0be825b00b901ae120841d047901760788429019d009e0a983a1005a08840bb8035004e09f492086db00e20ca401b81eb243601ac87b818500b901c6016802704420e8492086db04fa054c01a8071030a0624959805da2ce023c059805d043202a4707408f8756056478a8f491d3a0c8c7794071805a08840bb803500d6096c25085a703da0792035c6db019e10a400c806b1e923cbc1f6807880d71b6c2a1808500f1009e01380350121009e0358153005a08840bb802700e20e0c36d407180d600b40828153044200d4038837502060b2a038cf3500ba3cea035c177005a165409580350c72009c0969149024100b601681c680ab133c0a4402d80aa05f401a802d06f6449c0524037868a4cc2016c1a7031e00b40bb805522923ff4035810100aa3ff403583cf085617a421491b302ee0154008817d006a0a1c8ae803706ee09749648ac480d700d4804817700aa45240c7801102fa104402183cf236617a48ae803721622b1407f9142805b05dc02a818f229205f4016806b048e3ff403882010822457490d81ff0c1a03fa038c03500e2133c72083dd1c8901c633f84cf051e3a0a035c02d02ee01540c7914902561044215841b034e015402190b102ee45240c78ffd00d609f4047859500e20472035c055008642c40bb9149006a19fc2ca8618805b05dc02a818f229204ac035802d012a010c215913f0239025602a8177082500b602a81772292063c0be85950de60e7c208829b00860f4c858802d020d01ae02a8177025601ac04a8ffd048e165204ac18f014601540bb812b00d602548a4817d006a104402190b1012e428c01a8287074209ea04bc34f068e0eca04ac17700aa45240c7817d06ee1044021841b0852057419f83b280d7028c0bb80552292063c0be803500d60ddc13e867f045e00ec208804307a6106c214803708da057412e914b047101ae0bb80552292063c03584110086106c858807180aa010c0bb801100c2028c0bb8055002205f4010824b00ca04a41cf8449226e0282035c055034e3ff2030cb030152288a02ac153021e01540bb8061006a071c44d80b5054e0ebc1d883290656054c214842b079e093c038914b0d06027435b818d247219e41b0809700d60b4c2a2407180c2071c0c3817708520c6419589cd00aa06ec296889b0652054c2558179004212840f2405582ee018401a81c7030e226c194832b0022054c0f98227012e10a406d8545049e015418c8403010a1b6c08b870b1bd901860bb801102a606540c980e923c608d4113841b0856452c026815d0246054c0bb819323c608d405a8227032a01840e783a3012901860a981770326478c1138035046a106c2158195009a05742148055049e03a4038815700c206a48dd82c5159e2b243248a8a80e3054c0bb819323c6089c11a841b08560654026815d028601c2030c035015e01841dd828682bb061c8d980d5076d0256026819d04ca0a4c04a407180e2079204ec5b91fc501ae04e826d00d5054e01a86388247487c091402f805e2b3a0a4c28f1c91051e13284cf1d0d04560ec8d911e7e0fac79440d5806a207406a832b04c1035611080d5022a00da06ac1dd0442045406a9022821b04345e9872117a209345768391006a273c0e4814714da081450580a905762d1440e8bb905520c7c55a41478e422f441268aed03220e4401a89cf0392051c50580a905220aec5e08b45022620745dc41478e421b145e84015802a056404940b5869602d209ac231037904c631c80888187328c0614129940602a457041258716248a08ec11d024a168470c4125896a101208ecdff1c4212dc70e40f393e6349455d40d793da4a3c51d4035839200d206ac52d0375031e0f08097858e087203fcd9f012e0e540fb4049853a03542864035806a071a01bc19500864b8201ac0350092088401b8283055601fc0e18187087501fe6d080f10f26) (ReplayFast.packedGroup 6 0x9c120800f0012090c0e7801b02a2053417d82f705e600040f18035006e402478284dd022900de00e800f04f600f405b87190c7500d60e7867f00a9005601382410486003c0288009007a005401a9079023e0b9c2ca8067007e008201ac00f007a090412180510012073c00d884700d100561208243001e014400481cf002a006c0a8806b05ce284a00ac00f006e090412180510012148c2968145002a059423f916304d2008432b85948067003c0048243039e12f413a40278486013c0e3402585ce003a00ec01d00ca300a00ecbd3003a1174007803d004a090c007805117e6018409780de804b003c00e845d04fa003c0288563166e07ec568401d839e2a0a007c00f006a0984893800f006a0a32007c02b0066011c01382430792073c00781510b2a010414b8042801f010400e8027008e0e74012877d10e207e41478027008e0e7400e80250efa21c412183c90be213040fc866504c200cc00783a5009609ec1a391370682429471e8e450d1a174c138404b8096007417e80008097090c1e480270be204bc0198e2c804b009c023839d04864a941e4401d801e090c0e786e3003a01d4182807305320c041d284ef051100760238027073a158c00e812700820714012877b0cca402c39f804b000a2b22025c04704860f243928315170901060238027039e02f409f87251795009602387190066392200ec24307921b8c019800f039e0074012867f051e133c02084bb1ced00968c480248083073c33f828f099e38d200ec6e3004e003c12183c9003a090475c86e3025e068402089de8067073c06682730066003c12181cf029a0c1401580330486073c0a680b9008e009c00783c917921df4438804b13be02642a2930f1da5012e0138047073a090c39285c7170a199c0fc40338486003c2ca81cf029a033402583a5264e00ac3c9903b00662174146809b02360d7c011404b839e09cc06640478056011c02e89e6808f011c4f3802704860f242798b9918061cac60283d904162d52023c2430792009c4f3812f008e02040258175017a1d9441b8b86808f00c45664027839e2a0c0e78a63131a003c12183c90e4a29f40e481cf0486009c53681c701060fec0848d8d23c601b2007c0710486144400792a72292011c087400f80f207241218071039e18e40074079848601c428881c680ef00ac1304071803e071c0e48261103a0cd2035c243039e01a60f1815480cf01441338275097a35cc04080da80670c2c15b8024805700ac01940658486013c019405d95a20c7c5cc4057821a2f2a028c0090115013626b902080971e9486040498e4a13f40088be48087012c5bb40118436072a007c049007610a402883c90022010c026822d032a003c17d80c6802300ec7f3801080a301241e4803b085217c40288043009a006c0ad405187de3c9c79f8f41036607643498a6b011a04bc0328ebe809300ec02880910091014600b851100ce0982024c3c900460ae4097808301ca08ec6c6403b809e1042014c725167a03dc5034023802e17c200cc82b0cf5001e1e4805f0255001601d8639000e00a400281d9010a001400b8029000e006401d8049046a089c214842b051a008c20d8c27184a378402880bb07920fbc4e74051984a374c05d810a8047089c8d9928906fa047c04280d90046100c6c8404980760064145809b051900ee00380338392071a00cc019000e00cc121825f0c7100ce0038029002e00140458087006604340b780ac806718e400cc007030e00ec0148007000a089c11a84290392005c0c3808b0632021c1f78dd11bc206cc2018bca800f00a40028049019e012400f8029002e01440e4842b085246cc003828d25120df419a907e800f007c0288429049e383400b8029003207240248007006501460248029000a03c2024c02b0c71010622e89ce8057061c0e48291009d00a600b809280470ab44ef400580521dd40158f59262e00140158f5900520104005874300323adc02f80030012008a020c0031eb2061c816902704860a4412481bb099201041ad806a8083002400c824f1722008e8e78007810e01e2002c02b0052008c3ba8f59000a001c00b9083206a0c140b6820f039213bc1464007804600a40158f59028207241468141039213ba002c02b0046001481683e3009e002c2d3836303e207bc0e4825304a204441304005802e00ac7ac80290046001481a810e800b00ac19a82b306663d64003802900460014101814100a207241d28ff2800b0ccc7ac80890eea420c00280490cc20a12015c023005200ac1ea80410eea1b92020c0410125001600283a5058101460a0804983920a2a015c775229247fc8f18049009e00ac1e4404f802e039a024c00901ce1b9c1328009011645243ba850d23c601fc2678207018500ae03f8d9f00a212e41fe83951b99008e86d8187004644e412181bf00fa002c89c824303fa1dd402491b304b214e475b802b04dd01260279138804707f43ba8187009210a40118c150546367c02791ff23c60c64028839501fa084c09d8da6809f1dd40fe8c15054604f201dc2430375008e024841b000e46cc2f6804f139a07bc00f822f0076184c0118243017610fc8744023803e10a40e481fd030e1b9c8f183190046002413281cd0116021c1f78de11afa100c04c40238852061c18c91e30dce0afc0e481fd0eea)) (q (ReplayFast.packedGroup 5 0x20c2a586cc80bb0174044c02b224e007c00b807b1386281c573808306de02a407780f5029e074202ec05b002e176c893801f00f63d940a5805b00ba009c041802b01c603bc3a980f501f21f440a7812516d1017600f807b0109016e0159127003e005c02b804b00ea010c041836500ba038407180bf0152016c140804080bb012c3a987d1024a49cc02e401f803e015c025804d0ae602f41c79127008600ac07580b1015201d401c8040803f00ac03e801f010e15cc05e80b10045021e5c2872517a5007e1c7839d1731005601581390362002400a8057008201d40268025017a13a43bd91270ea6010c04180a901b900560d89127002a449c09c81b100be1af412786470012007c0438a0b130a288c4f6839d0aea02f40584087810e26845768a3b16062bc42748667032e152c07c831b0c0a1dda043c0a906de022c043898d011229ca045c9cf1772022604180f901dd021e1b780a9014e0f7a00acbc1002a2fcc53a8af7073a0f7a01ac1910069021627e804080ff1d4c060402b80560242011c02b004501f601582b880f300ac09940758056277a039c02b033101c6015827080db00ac0fa406b80560a3a000c00104fd01a6000848c80cf00049564065805618fa02ec02b16ed016e0158b3280b300ac600405580562f72026c02b14f9012e0158b94808f00ac5a84045800214fa021c02b15fd01060158a1a807f00ac33f4037800206fa01ac001037500ce00081ac804f02a4030872515cd00960158c028043011452c9080803f00ac0008009026a11ac12290510261007603782a0803705f442e401580b62852007c02b1591002e35a80aa800f005c883400387f64c1a000c01500420194121852300060c6400385e3001e016c00e805100120004005801f067a1b7408f900b0e323a6a005c2430006003c010805b00a200240e7800b20761e4c0a6885d0236056a005c2430006071c2918319002a019400584290be618fc208400b804a00040078243000604ac1bd800b073e0ecc00481cf0a6614c46d5835504d604dc049801b006d009603282430006073c17640158042003c005839f00ca090c29180030632001c2f1812b06f6428c35986dd0766007c0e382fb00290086012800b8486000c5e080650486000c02d812b003a073c13a8545041229d41ce83df224e2bda001c00f0006003c0288027048200d4005803307de3afa005c035004e002c00ac00f0012024c00782e7048200741218051001214cc298852f0a46056c27a8719000214d4319803d00b2013408a400b801e0e7c01a8015004e090412180510012428c0108075034644ac184815b001600f44114035802a) (ReplayFast.packedGroup 4 0x4009820504ee01bc03b911524464954806800b084a0112000c00102be01f4000c00109da00e40cd80030012005400d807500ee1c0c88a9223000a015400c842500d10016001804b0382011c3678005001d006e000800908ba000c2768015017a008c5ff877b0ea616fc018401580a204bc5ff8afb0041002602b803517a604e40314003802a04ac00f803d0006015c0128571001201d400d8079017a0e7401580b08037000c02c8041001201d41338249024e0154827876d00a6016a001c02d000601b4030800908ba006c00e80fb00ba099c0938265017209240d3808309da03843a787510eaa014c2de80f2803b08dc540898d13da035c054807f0edd006e22e800300da002407d8079036a0674132826707460ddc13e82490766019c3cc884700d600fc00d809f1d363ce46ca801d02d23d0a036c01300f1018693980788007000c036802d007a018451083df073a3012030c45d007a02f438e8ff7144500b65e8871d17a5000e0168399037211340dc800900e600ac04180b1000615d45e9402d805e002407d808100c21c741ce802d17a1018613e8b3680bb2dec38e8b7c80b7020c07c831b02e1007e03b8015802a007c1e44035810e015a00fc01f00f60224042803500ba02e4893801f00f602247b2805b0e4a08c4011806117ca))) (q (q (ReplayFast.packedGroup 3 0x6da004c005000601445ff877b0ea602f4012845d0b7e00ba002c0770002005c0028009001a004c008800b03a2003c1b7912715cd003e009800d08aa00040074013800202145034011903a0004002800d08aa00445cc8b3d00520dac007d127001d004640e80050e4a2d5407b912706ce0004002800f804e020c077400d88aa0004025802500820e441b3800d00aa2074023912701ee010c04180a901dd0036025800100820d9c00180110d7a0dc403882a88017000400180850e4a0d9c5f2804901f2152c35e800d06820dc4323838516aa009c58182550676067a004c191006d00162ed80748003000c25981a50336) (ReplayFast.packedGroup 2 0x1e00181b30966001400481b1150601343338007009e000c259800500a20fbc0418faf22923792003c0050012017c1278191000612cc2f98065007610a400380328013002400184b300f2013c0d34009801200b402b4009800600140288bff0ef61cfc05e831500120014001805117fe1de439e812f0e32)) (q (ReplayFast.packedGroup 1 0x6c40038a6d14162f4c28181130eee2ee43aa881d168a03dc15e912715d9001e001856b000a014401583ef0366001c09780bd17fe33fc3bc851f0699) (ReplayFast.packedGroup 0 0x6000400280510012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25968 : (runProg 6 (evenMask 217) (s25968,get4 s25968 0) p25968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h84 h88 h100 h102 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5133,Z980,Z980⟩,⟨Z1829,(R (R Z5869 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z158 8),Z4074,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u88 Z1236 88),(R (R Z5310 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2157,Z6258,Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),Z7153,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z486,Z4402,Z486,Z486⟩,⟨Z1408,(R (R Z5506 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2265 u60 60),Z6536,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7417 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z601,Z4909,Z601,Z601⟩,⟨(R u93 Z1533 93),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 Z2449 64),Z6774,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3488,Z7689,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R (R Z5190 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u102 Z1956 102),Z6000,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2644,Z7020,Z2644,Z2644⟩⟩,⟨⟨Z244,Z4170,Z244,Z244⟩,⟨Z1316,(R (R Z5362 u84 84) u127 127),Z1316,Z1316⟩,⟨Z2180,(R (R Z6300 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u88 Z2873 88),Z7205,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z509,(R Z4524 u103 103),Z509,Z509⟩,⟨(R Z1437 u60 60),(R (R Z5565 u103 103) u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2312 45),Z6588,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3268 64),(R (R Z7448 u16 16) u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4963 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2500 49),Z6800,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3530,Z7743,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),(R Z5225 u100 100),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1983,Z6096,Z1983,Z1983⟩,⟨(R u113 Z2714 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,(R (R Z4243 u60 60) u124 124),Z320,Z320⟩,⟨Z1348,(R Z5408 u84 84),Z1348,Z1348⟩,⟨Z2212,(R (R Z6342 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2953,(R (R Z7301 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z545,(R Z4630 u103 103),Z545,Z545⟩,⟨(R u29 Z1483 29),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,⟨Z3337,(R (R Z7469 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z747 u16 16),Z5008,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6837,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,Z7805,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R Z5257 u127 127),Z1161,Z1161⟩,⟨(R u8 Z2049 8),Z6172,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u102 Z2780 102),Z7096,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4306 u84 84),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1381,(R (R Z5451 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2236,Z6436,Z2236,Z2236⟩,⟨(R Z2998 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z573,(R (R Z4698 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1499 93),(R Z5682 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6742,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5052,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R Z5849 u127 127),Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5154 u60 60) u100 100) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,Z5960,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z165,(R Z4084 u100 100),Z165,Z165⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5322 u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2162,Z6268,Z2162,Z2162⟩,⟨(R u64 Z2842 64),Z7163,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z495,Z4426,Z495,Z495⟩,⟨Z1412,Z5526,Z1412,Z1412⟩,⟨Z2275,Z6546,Z2275,Z2275⟩,⟨Z3158,(R (R Z7434 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z611,(R Z4929 u103 103),Z611,Z611⟩,⟨Z1553,(R (R Z5735 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2472,(R (R Z6783 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R Z5196 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1962 102),Z6012,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2651,Z7039,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z261 8),(R Z4187 u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1327,(R (R Z5375 u84 84) u100 100),Z1327,Z1327⟩,⟨Z2184,(R (R Z6314 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u88 Z2882 88),Z7239,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z513,(R (R Z4543 u60 60) u124 124),Z513,Z513⟩,⟨Z1445,(R (R Z5574 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3278 64),(R (R Z7455 u16 16) u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4971 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5773 u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3538,Z7770,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),(R (R Z5232 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1996,(R (R Z6112 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2749,(R (R Z7078 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4258 u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1355,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1355,Z1355⟩,⟨Z2217,Z6358,Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z7314,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z555,(R (R (R Z4640 u60 60) u103 103) u124 124),Z555,Z555⟩,⟨(R u93 Z1487 93),Z5633,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z6692,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,(R (R Z7476 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z768,(R Z5014 u100 100),Z768,Z768⟩,⟨(R Z1734 u38 38),(R (R Z5831 u103 103) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2524 49),Z6842,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7833,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),(R Z5287 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,Z7128,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1385,Z1385⟩,⟨Z2240,Z6500,Z2240,Z2240⟩,⟨Z3018,(R (R Z7403 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z580,(R (R Z4711 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1505 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6755,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,Z7552,Z3451,Z3451⟩⟩,⟨⟨Z907,(R Z5056 u127 127),Z907,Z907⟩,⟨(R Z1815 u100 100),Z5853,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z5174,Z992,Z992⟩,⟨Z1837,(R (R Z5972 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4122,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u29 Z1255 29),(R Z5338 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,Z6280,Z2171,Z2171⟩,⟨(R u64 Z2848 64),(R (R Z7192 u16 16) u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z499,(R (R Z4459 u60 60) u124 124),Z499,Z499⟩,⟨Z1416,Z5537,Z1416,Z1416⟩,⟨(R (R Z2292 u100 100) u124 124),Z6560,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R Z3206 u128 128),(R (R Z7438 u16 16) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z615,(R (R Z4942 u84 84) u100 100),Z615,Z615⟩,⟨(R u29 Z1557 29),Z5745,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6787 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3503,Z7716,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z5206 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),Z6024,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7057,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z290,Z4206,Z290,Z290⟩,⟨Z1333,(R (R (R Z5381 u84 84) u100 100) u127 127),Z1333,Z1333⟩,⟨Z2188,(R (R Z6328 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u49 Z2895 49),Z7273,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,(R Z4568 u100 100),Z522,Z522⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5580 u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z6630,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R (R Z7459 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4988 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1643 88),(R (R Z5785 u100 100) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3543,Z7780,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨(R u88 Z1133 88),Z5242,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨(R Z2760 u38 38),Z7084,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4273 u84 84) u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z1359,Z1359⟩,⟨Z2223,Z6408,Z2223,Z2223⟩,⟨Z2982,Z7346,Z2982,Z2982⟩⟩,⟨⟨Z561,(R (R Z4648 u103 103) u127 127),Z561,Z561⟩,⟨(R u93 Z1491 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6722,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3394,(R (R Z7483 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R Z774 u80 80),Z5037,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1756 102),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2528 49),Z6849,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1179 88),(R (R Z5291 u103 103) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z2121 109),Z6212,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z7137,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,(R (R Z5491 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2244,Z6512,Z2244,Z2244⟩,⟨Z3045,(R (R Z7407 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4723 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),Z6761,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3456,Z7583,Z3456,Z3456⟩⟩,⟨⟨(R Z933 u84 84),(R Z5083 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,(R (R Z5860 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6874,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z5186 u127 127),Z999,Z999⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5980,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2626,Z7002,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5353 u84 84) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R (R Z6294 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u64 Z2857 64),(R (R Z7196 u16 16) u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z504,(R (R Z4504 u60 60) u124 124),Z504,Z504⟩,⟨Z1424,(R Z5560 u103 103),Z1424,Z1424⟩,⟨(R u45 Z2302 45),Z6576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3216 64),(R (R Z7444 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4951 u84 84) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3510,Z7735,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5217,Z1101,Z1101⟩,⟨(R u102 Z1973 102),Z6052,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z7068 u16 16) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z300,(R Z4222 u103 103),Z300,Z300⟩,⟨Z1343,(R Z5399 u84 84),Z1343,Z1343⟩,⟨Z2199,(R (R Z6336 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u113 Z2933 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R Z4583 u100 100),Z541,Z541⟩,⟨(R u29 Z1473 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6644,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R (R Z7464 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z724,Z4997,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6830,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,Z7794,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3852,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1137 88),Z5253,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u8 Z2037 8),Z6153,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u102 Z2772 102),Z7089,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4294 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1369,(R (R Z5428 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨(R Z2994 u124 124),Z7377,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4684 u60 60) u124 124),Z565,Z565⟩,⟨(R u93 Z1495 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3415,Z7494,Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5048 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1787,(R (R Z5844 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z6856,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4055,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u88 Z1184 88),Z5305,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2150,Z6242,Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u127 127),Z7146,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z472,(R Z4366 u127 127),Z472,Z472⟩,⟨Z1395,(R (R Z5500 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2255,Z6525,Z2255,Z2255⟩,⟨(R Z3049 u124 124),(R (R Z7413 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,(R (R (R Z4728 u60 60) u124 124) u127 127),Z594,Z594⟩,⟨(R u93 Z1529 93),Z5703,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6769,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,Z7613,Z3463,Z3463⟩⟩,⟨⟨Z959,(R (R Z5112 u60 60) u124 124),Z959,Z959⟩,⟨Z1825,(R Z5865 u127 127),Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3715,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z982,(R (R Z5135 u60 60) u124 124),Z982,Z982⟩,⟨Z1830,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z159 8),Z4075,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u88 Z1242 88),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2158,Z6260,Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),Z7154,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z488,Z4415,Z488,Z488⟩,⟨Z1409,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1409,Z1409⟩,⟨(R Z2266 u60 60),Z6540,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7418 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4916,Z605,Z605⟩,⟨(R u93 Z1534 93),(R Z5727 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2452 64),(R (R Z6779 u16 16) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3489,Z7691,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u102 Z1957 102),Z6004,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2647,Z7022,Z2647,Z2647⟩⟩,⟨⟨Z247,(R (R Z4178 u60 60) u124 124),Z247,Z247⟩,⟨Z1321,(R (R Z5363 u84 84) u100 100),Z1321,Z1321⟩,⟨Z2181,(R (R Z6306 u16 16) u80 80),Z2181,Z2181⟩,⟨(R u88 Z2876 88),Z7208,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z510,Z4535,Z510,Z510⟩,⟨(R Z1439 u60 60),Z5567,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3272 64),(R (R Z7451 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z671,(R Z4965 u127 127),Z671,Z671⟩,⟨(R u93 Z1582 93),(R Z5769 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),Z6801,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3531,Z7748,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R Z5227 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1984,Z6106,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z4247,Z340,Z340⟩,⟨Z1349,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1349,Z1349⟩,⟨Z2213,(R (R Z6343 u16 16) u80 80),Z2213,Z2213⟩,⟨Z2965,(R (R Z7303 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z546,(R Z4636 u103 103),Z546,Z546⟩,⟨(R u93 Z1484 93),(R Z5627 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6668,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7470 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5009 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5827 u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,Z7808,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R Z5265 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u8 Z2050 8),(R (R Z6174 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2782,Z7101,Z2782,Z2782⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4310 u84 84) u127 127),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1382,Z5452,Z1382,Z1382⟩,⟨Z2237,Z6440,Z2237,Z2237⟩,⟨Z2999,(R (R Z7400 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z574,(R (R Z4699 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1501 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6743,Z2382,Z2382⟩,⟨Z3427,Z7536,Z3427,Z3427⟩⟩,⟨⟨Z883,(R Z5053 u127 127),Z883,Z883⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5850 u60 60) u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z6864,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4111 u60 60) u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2164,Z6272,Z2164,Z2164⟩,⟨Z2843,(R (R Z7173 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z496,(R Z4431 u100 100),Z496,Z496⟩,⟨Z1413,Z5527,Z1413,Z1413⟩,⟨Z2281,Z6548,Z2281,Z2281⟩,⟨(R u64 Z3169 64),(R (R Z7435 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4932,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u128 128),(R (R Z6784 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3496,Z7703,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1963 102),Z6016,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2652 u60 60),Z7049,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z281,Z4194,Z281,Z281⟩,⟨Z1328,(R (R Z5378 u84 84) u100 100),Z1328,Z1328⟩,⟨Z2185,(R (R Z6316 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u88 Z2885 88),Z7241,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z517,(R (R Z4544 u60 60) u124 124),Z517,Z517⟩,⟨Z1451,(R Z5576 u127 127),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3279 64),(R (R Z7456 u16 16) u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z696,Z4974,Z696,Z696⟩,⟨Z1606,(R (R (R Z5780 u60 60) u100 100) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6809,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3539,Z7771,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),Z5233,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1998,Z6120,Z1998,Z1998⟩,⟨(R Z2755 u38 38),(R (R Z7079 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4262 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1356,(R Z5413 u84 84),Z1356,Z1356⟩,⟨Z2219,Z6378,Z2219,Z2219⟩,⟨(R Z2972 u60 60),Z7323,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z557,(R Z4643 u103 103),Z557,Z557⟩,⟨(R u93 Z1488 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z6696,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,(R (R Z7477 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5018 u60 60) u100 100) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1735 u38 38),(R (R (R Z5832 u60 60) u103 103) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2525 49),Z6843,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7834,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1175 88),(R Z5288 u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2110 109),Z6196,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z7130,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1386,(R (R Z5472 u100 100) u127 127),Z1386,Z1386⟩,⟨Z2241,Z6504,Z2241,Z2241⟩,⟨(R Z3020 u60 60),(R (R Z7404 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z581,(R (R Z4712 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1506 29),Z5694,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),Z6757,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3452,Z7555,Z3452,Z3452⟩⟩,⟨⟨(R Z930 u84 84),Z5068,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5854 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z6870,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R (R Z5175 u60 60) u124 124),Z993,Z993⟩,⟨Z1838,Z5973,Z1838,Z1838⟩,⟨(R u113 Z2615 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z4126 u84 84),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u29 Z1267 29),(R (R Z5342 u84 84) u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2172,Z6284,Z2172,Z2172⟩,⟨(R u64 Z2851 64),(R (R Z7193 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z500,Z4470,Z500,Z500⟩,⟨Z1418,(R (R Z5539 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2298 45),Z6564,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3207 u128 128),(R (R Z7439 u16 16) u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4944 u84 84) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5746 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6788 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3505,Z7718,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R (R Z5207 u84 84) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),(R (R Z6042 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7060,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4207,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1335,(R (R Z5392 u84 84) u103 103),Z1335,Z1335⟩,⟨Z2189,(R (R Z6330 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R Z4576 u100 100),Z531,Z531⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5581 u60 60) u124 124),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6632,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R (R Z7461 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u80 80),Z4989,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5786 u60 60) u100 100) u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z6813,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7782,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3845,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2002,Z6140,Z2002,Z2002⟩,⟨Z2762,Z7085,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4274 u84 84) u100 100),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R (R Z5417 u84 84) u127 127),Z1360,Z1360⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,⟨Z2989,Z7351,Z2989,Z2989⟩⟩,⟨⟨Z562,(R (R Z4663 u60 60) u124 124),Z562,Z562⟩,⟨(R u93 Z1492 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6724,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3395,(R (R Z7484 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z776,(R (R Z5039 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2529 49),Z6850,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1180 88),(R (R Z5295 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2122 109),Z6224,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z7138,Z2807,Z2807⟩⟩,⟨⟨Z455,Z4355,Z455,Z455⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2246,Z6516,Z2246,Z2246⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7408 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4724 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1510 29),Z5700,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,Z7606,Z3458,Z3458⟩⟩,⟨⟨Z934,(R (R (R Z5085 u60 60) u84 84) u124 124),Z934,Z934⟩,⟨Z1822,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6875,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R Z5187 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u102 Z1951 102),Z5986,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2628,Z7004,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,(R (R Z6296 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2867,(R (R Z7198 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z506,(R Z4511 u127 127),Z506,Z506⟩,⟨Z1425,(R Z5561 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3237,(R (R Z7445 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4953,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5762 u100 100) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6793,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3512,Z7736,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R (R Z5219 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u102 Z1974 102),Z6068,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7069 u16 16) u80 80),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4231,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1344,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1344,Z1344⟩,⟨Z2209,(R (R Z6338 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2942,(R (R Z7298 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z542,(R (R Z4587 u100 100) u127 127),Z542,Z542⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7465 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z741,(R (R Z4999 u60 60) u124 124),Z741,Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6831,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3581,Z7797,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5254,Z1140,Z1140⟩,⟨(R u8 Z2039 8),Z6160,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u102 Z2774 102),Z7091,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4300 u84 84),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1370,Z5438,Z1370,Z1370⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨(R Z2995 u124 124),Z7378,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z567,Z4687,Z567,Z567⟩,⟨(R u93 Z1496 93),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6734,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3417,Z7495,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5049,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1788,(R Z5846 u127 127),Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4062,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1200,(R Z5306 u127 127),Z1200,Z1200⟩,⟨Z2151,Z6244,Z2151,Z2151⟩,⟨(R Z2835 u127 127),Z7147,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨Z1396,Z5501,Z1396,Z1396⟩,⟨Z2257,Z6527,Z2257,Z2257⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7414 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z595,(R Z4731 u127 127),Z595,Z595⟩,⟨(R u93 Z1530 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z6770,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z7618,Z3464,Z3464⟩⟩,⟨⟨Z960,Z5121,Z960,Z960⟩,⟨Z1826,(R (R Z5866 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2587 49),Z6923,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z983 u84 84),Z5143,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1831,(R (R (R Z5872 u60 60) u124 124) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z160 8),Z4078,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5312 u127 127),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2159,Z6264,Z2159,Z2159⟩,⟨Z2840,Z7158,Z2840,Z2840⟩⟩,⟨⟨Z489,(R Z4418 u127 127),Z489,Z489⟩,⟨Z1410,(R (R Z5518 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2269,Z6542,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7419 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,(R (R Z4918 u60 60) u124 124),Z606,Z606⟩,⟨(R u93 Z1535 93),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),(R (R Z6780 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1015 u24 24),(R Z5193 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u102 Z1960 102),Z6006,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2649 u60 60),Z7023,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z250 8),(R (R Z4179 u60 60) u124 124),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1322,(R Z5368 u84 84),Z1322,Z1322⟩,⟨Z2182,(R (R Z6308 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2878,Z7209,Z2878,Z2878⟩⟩,⟨⟨Z511,Z4538,Z511,Z511⟩,⟨Z1440,(R (R Z5569 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6594,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3273 64),(R (R Z7453 u16 16) u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4966,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3533,Z7754,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),Z5229,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1987,Z6108,Z1987,Z1987⟩,⟨Z2731,(R (R Z7076 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z343,(R Z4251 u127 127),Z343,Z343⟩,⟨Z1353,(R Z5410 u84 84),Z1353,Z1353⟩,⟨Z2214,(R (R Z6344 u16 16) u80 80),Z2214,Z2214⟩,⟨(R Z2967 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z548,(R (R (R Z4638 u60 60) u103 103) u124 124),Z548,Z548⟩,⟨(R u93 Z1485 93),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,(R (R Z7472 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z750,Z5010,Z750,Z750⟩,⟨Z1712,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1712,Z1712⟩,⟨Z2522,Z6840,Z2522,Z2522⟩,⟨Z3593,Z7818,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5274 u60 60) u100 100) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z2070 102),(R (R Z6176 u16 16) u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2787,Z7120,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,⟨Z2238,Z6444,Z2238,Z2238⟩,⟨Z3011,(R (R Z7401 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z575,(R (R Z4700 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1502 29),(R Z5685 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6745,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3432,Z7546,Z3432,Z3432⟩⟩,⟨⟨Z894,(R (R Z5054 u60 60) u124 124),Z894,Z894⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5851 u60 60) u124 124) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6865,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,Z5172,Z988,Z988⟩,⟨Z1835,Z5968,Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4115,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5332 u84 84) u103 103),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2165,Z6276,Z2165,Z2165⟩,⟨(R u64 Z2845 64),(R (R Z7188 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z497,Z4450,Z497,Z497⟩,⟨Z1414,(R (R Z5529 u60 60) u124 124),Z1414,Z1414⟩,⟨(R Z2290 u100 100),Z6552,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3183,(R (R Z7436 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4934 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),Z5743,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2483 u80 80),(R (R Z6785 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3498,Z7706,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z5203 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1966 102),Z6018,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2653 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u102 Z282 102),Z4198,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1329,(R (R (R (R Z5379 u60 60) u84 84) u100 100) u124 124),Z1329,Z1329⟩,⟨Z2186,(R (R Z6322 u16 16) u80 80),Z2186,Z2186⟩,⟨(R Z2887 u128 128),Z7242,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z518,(R Z4550 u127 127),Z518,Z518⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5578 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z6616,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3280 64),(R (R Z7457 u16 16) u80 80),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z714,(R (R Z4976 u60 60) u124 124),Z714,Z714⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5783 u60 60) u100 100) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),Z6810,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z7776,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1125 88),(R Z5234 u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1999,Z6132,Z1999,Z1999⟩,⟨(R Z2757 u38 38),(R (R Z7080 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4266 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1357,(R (R Z5414 u84 84) u127 127),Z1357,Z1357⟩,⟨Z2220,Z6389,Z2220,Z2220⟩,⟨Z2978,Z7326,Z2978,Z2978⟩⟩,⟨⟨Z559,(R (R Z4646 u103 103) u127 127),Z559,Z559⟩,⟨(R u93 Z1489 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6704,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3392,(R (R Z7479 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R Z772 u80 80),(R Z5031 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1736,(R Z5833 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6846,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,Z7840,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2115 109),Z6204,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2801,Z7131,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z441 65),(R Z4331 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1388,Z1388⟩,⟨Z2242,Z6508,Z2242,Z2242⟩,⟨(R Z3023 u60 60),(R (R Z7405 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z585,(R Z4718 u127 127),Z585,Z585⟩,⟨(R u29 Z1507 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6758,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,Z7564,Z3454,Z3454⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5070 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,(R (R Z5857 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R (R Z5180 u60 60) u124 124),Z997,Z997⟩,⟨Z1840,Z5974,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z4130,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u93 Z1281 93),(R Z5347 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2173,Z6286,Z2173,Z2173⟩,⟨Z2852,(R (R Z7194 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z501,(R Z4475 u100 100),Z501,Z501⟩,⟨Z1419,(R (R Z5543 u100 100) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z6572,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3208 u128 128),(R (R Z7441 u16 16) u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4947 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5747 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6789 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3506,Z7733,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z5210,Z1091,Z1091⟩,⟨(R u102 Z1971 102),(R (R Z6043 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2677 u84 84) u100 100),Z7064,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4215 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1336,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1336,Z1336⟩,⟨Z2197,(R (R Z6332 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R (R (R Z4579 u60 60) u100 100) u124 124),Z536,Z536⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5584 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z6636,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R (R Z7462 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u80 80),(R Z4990 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5787 u60 60) u100 100) u124 124) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6816,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z7784,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1135 88),(R Z5246 u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2030,Z6142,Z2030,Z2030⟩,⟨(R u102 Z2770 102),Z7086,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4275 u84 84) u100 100),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1362,(R Z5423 u103 103),Z1362,Z1362⟩,⟨Z2225,Z6416,Z2225,Z2225⟩,⟨Z2991,Z7364,Z2991,Z2991⟩⟩,⟨⟨Z563,Z4679,Z563,Z563⟩,⟨(R u93 Z1493 93),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6725,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3397,(R (R Z7486 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5044 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R (R Z5840 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6851,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1181 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2133,(R (R Z6234 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2809,Z7139,Z2809,Z2809⟩⟩,⟨⟨Z459,(R (R Z4358 u60 60) u124 124),Z459,Z459⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨Z2249,Z6520,Z2249,Z2249⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5701 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6765,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,Z7607,Z3460,Z3460⟩⟩,⟨⟨Z936,(R (R Z5099 u60 60) u124 124),Z936,Z936⟩,⟨Z1823,(R (R Z5863 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z6881,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z5188,Z1004,Z1004⟩,⟨(R u102 Z1953 102),Z5988,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2635,Z7007,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z232 65),(R Z4151 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R Z5358 u84 84),Z1304,Z1304⟩,⟨Z2178,(R (R Z6297 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u88 Z2870 88),(R (R Z7199 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z507,(R Z4516 u100 100),Z507,Z507⟩,⟨Z1427,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1427,Z1427⟩,⟨(R u45 Z2304 45),Z6580,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3266 64),(R (R Z7446 u16 16) u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4954,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5764 u100 100) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),Z6795,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3527,Z7741,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨(R u102 Z1975 102),Z6080,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2682 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),Z4239,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1345,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1345,Z1345⟩,⟨Z2210,(R (R Z6340 u16 16) u80 80),Z2210,Z2210⟩,⟨Z2946,(R (R Z7299 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z543,(R (R Z4588 u100 100) u127 127),Z543,Z543⟩,⟨(R u29 Z1476 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R (R Z7466 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z745 u16 16),Z5000,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5823 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3582,Z7798,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3855,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z5255 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u8 Z2040 8),Z6162,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2775,Z7092,Z2775,Z2775⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1374,(R (R Z5440 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨(R Z2996 u124 124),Z7383,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z568,(R Z4691 u127 127),Z568,Z568⟩,⟨(R u93 Z1497 93),(R Z5670 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6735,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3420,Z7496,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5050 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5847 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6858,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4070,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u88 Z1229 88),(R (R Z5307 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2152,Z6252,Z2152,Z2152⟩,⟨(R Z2836 u103 103),Z7150,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z478,(R Z4390 u103 103),Z478,Z478⟩,⟨Z1406,(R Z5502 u127 127),Z1406,Z1406⟩,⟨Z2260,Z6528,Z2260,Z2260⟩,⟨(R Z3051 u127 127),(R (R Z7415 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R u93 Z1531 93),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6772,Z2435,Z2435⟩,⟨Z3465,Z7621,Z3465,Z3465⟩⟩,⟨⟨Z962,Z5122,Z962,Z962⟩,⟨Z1827,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z6925,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z984 u84 84),(R (R Z5145 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1832,Z5956,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z161,(R Z4083 u100 100),Z161,Z161⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5313 u84 84),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z2160,Z6266,Z2160,Z2160⟩,⟨Z2841,Z7159,Z2841,Z2841⟩⟩,⟨⟨Z492,Z4422,Z492,Z492⟩,⟨Z1411,(R Z5524 u103 103),Z1411,Z1411⟩,⟨Z2272,Z6544,Z2272,Z2272⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4923,Z607,Z607⟩,⟨(R u93 Z1536 93),(R (R Z5731 u103 103) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2466,(R (R Z6782 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3493,Z7698,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z5194 u84 84),Z1042,Z1042⟩,⟨(R u102 Z1961 102),Z6008,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2650 u60 60),Z7027,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z259 8),Z4183,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1323,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1323,Z1323⟩,⟨Z2183,(R (R Z6310 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u88 Z2879 88),Z7238,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z512,(R (R Z4542 u60 60) u124 124),Z512,Z512⟩,⟨Z1442,Z5573,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6604,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3274 64),(R (R Z7454 u16 16) u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4967,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5772 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6804,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3536,Z7769,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),Z5230,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1990,(R (R Z6110 u16 16) u80 80),Z1990,Z1990⟩,⟨Z2734,(R (R Z7077 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),(R Z4254 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,(R (R Z5411 u84 84) u127 127),Z1354,Z1354⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨(R Z2969 u60 60),Z7307,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z550,(R (R (R Z4639 u60 60) u103 103) u124 124),Z550,Z550⟩,⟨(R u93 Z1486 93),Z5632,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6680,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R (R Z7474 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z767,(R Z5011 u127 127),Z767,Z767⟩,⟨(R Z1733 u38 38),(R Z5830 u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2523 49),Z6841,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,Z7821,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R Z5286 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6184,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2795,Z7124,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z5461 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2239,Z6496,Z2239,Z2239⟩,⟨Z3012,(R (R Z7402 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z579,(R (R Z4710 u60 60) u124 124),Z579,Z579⟩,⟨(R u29 Z1503 29),Z5688,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2384 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩,⟨⟨Z906,(R (R (R Z5055 u60 60) u124 124) u127 127),Z906,Z906⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5852 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z6867,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z5173,Z991,Z991⟩,⟨Z1836,(R (R Z5970 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2613 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4119 u127 127),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1254,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1254,Z1254⟩,⟨Z2170,Z6278,Z2170,Z2170⟩,⟨Z2846,(R (R Z7191 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z498,(R (R Z4458 u60 60) u124 124),Z498,Z498⟩,⟨Z1415,(R Z5531 u127 127),Z1415,Z1415⟩,⟨(R Z2291 u124 124),Z6556,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3205 u128 128),(R (R Z7437 u16 16) u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4938 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6786 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),Z6020,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2654 u60 60),Z7054,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u102 Z283 102),Z4203,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1330,(R (R Z5380 u84 84) u100 100),Z1330,Z1330⟩,⟨Z2187,(R (R Z6326 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2893,Z7267,Z2893,Z2893⟩⟩,⟨⟨Z519,(R (R Z4559 u100 100) u103 103),Z519,Z519⟩,⟨(R Z1462 u124 124),Z5579,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2319 109),Z6620,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3284 64),(R (R Z7458 u16 16) u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4986,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u88 Z1637 88),(R Z5784 u100 100),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2510 113),Z6811,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,Z7778,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1132 88),Z5235,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2000,Z6134,Z2000,Z2000⟩,⟨(R Z2758 u38 38),Z7082,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4270 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1358,Z1358⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨Z2979,Z7344,Z2979,Z2979⟩⟩,⟨⟨Z560,(R (R Z4647 u103 103) u127 127),Z560,Z560⟩,⟨(R u93 Z1490 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,(R (R Z7481 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1755 102),(R (R Z5834 u103 103) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2527 49),Z6848,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1178 88),(R Z5290 u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z2116 109),Z6208,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2802,Z7132,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),(R Z4338 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z5486 u103 103),Z1389,Z1389⟩,⟨Z2243,Z6510,Z2243,Z2243⟩,⟨Z3041,(R (R Z7406 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4722 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5697 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6759,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z7582,Z3455,Z3455⟩⟩,⟨⟨(R Z932 u84 84),(R Z5074 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,(R Z5859 u127 127),Z1820,Z1820⟩,⟨Z2575,Z6872,Z2575,Z2575⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z5184 u60 60) u124 124),Z998,Z998⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5978,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2617 113),Z6990,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4134,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,Z6288,Z2174,Z2174⟩,⟨(R u64 Z2854 64),(R (R Z7195 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z503,(R (R Z4503 u60 60) u124 124),Z503,Z503⟩,⟨Z1421,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1421,Z1421⟩,⟨(R u45 Z2300 45),Z6574,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,(R (R Z7442 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3508,Z7734,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5214 u103 103),Z1095,Z1095⟩,⟨(R u102 Z1972 102),(R (R Z6044 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7066,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4216 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1337,(R (R Z5395 u84 84) u103 103),Z1337,Z1337⟩,⟨Z2198,(R (R Z6334 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z539,(R (R (R Z4580 u60 60) u100 100) u124 124),Z539,Z539⟩,⟨(R u29 Z1470 29),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6640,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z7463 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z722,(R Z4992 u100 100),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5818 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6829,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3568,Z7785,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1136 88),(R Z5250 u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2036,Z6148,Z2036,Z2036⟩,⟨Z2771,Z7088,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4276 u84 84) u100 100),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨Z2229,Z6420,Z2229,Z2229⟩,⟨(R Z2993 u124 124),Z7372,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z564,(R (R Z4683 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1494 93),Z5658,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6726,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3413,Z7490,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5047,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R Z5842 u127 127),Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z6854,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,⟨(R u88 Z1182 88),(R (R Z5304 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2136,(R (R Z6236 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2810,Z7141,Z2810,Z2810⟩⟩,⟨⟨Z471,Z4363,Z471,Z471⟩,⟨Z1394,(R (R Z5496 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2251,Z6524,Z2251,Z2251⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R (R (R Z4727 u60 60) u124 124) u127 127),Z593,Z593⟩,⟨(R u93 Z1528 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6766,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,Z7612,Z3462,Z3462⟩⟩,⟨⟨Z941,Z5110,Z941,Z941⟩,⟨Z1824,Z5864,Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z5189 u127 127),Z1005,Z1005⟩,⟨(R u102 Z1954 102),Z5992,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2640,Z7017,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1307,Z1307⟩,⟨Z2179,(R (R Z6298 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2872,(R (R Z7200 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z508,(R Z4522 u103 103),Z508,Z508⟩,⟨Z1430,(R Z5564 u103 103),Z1430,Z1430⟩,⟨(R u45 Z2306 45),Z6586,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3267 64),(R (R Z7447 u16 16) u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4961,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),Z6799,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3528,Z7742,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5223,Z1114,Z1114⟩,⟨(R u102 Z1976 102),Z6092,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2708 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4242 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1347,(R (R Z5407 u84 84) u127 127),Z1347,Z1347⟩,⟨Z2211,(R (R Z6341 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2952,(R (R Z7300 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z544,(R Z4627 u103 103),Z544,Z544⟩,⟨(R u29 Z1477 29),(R (R Z5609 u100 100) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R (R Z7468 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z746 u16 16),(R Z5001 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5824 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6834,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3585,Z7803,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5256,Z1148,Z1148⟩,⟨(R u8 Z2048 8),Z6164,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u102 Z2776 102),Z7093,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R Z4303 u60 60) u84 84) u124 124),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨Z2235,Z6432,Z2235,Z2235⟩,⟨Z2997,Z7386,Z2997,Z2997⟩⟩,⟨⟨Z569,(R (R Z4697 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1498 93),(R Z5681 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6739,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5051 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1791,Z5848,Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z6861,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩⟩,⟨⟨⟨Z157,Z4071,Z157,Z157⟩,⟨(R u88 Z1231 88),Z5308,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2156,Z6256,Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),Z7152,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4399,Z483,Z483⟩,⟨Z1407,(R (R Z5503 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2263 u60 60),Z6534,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7416 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z600,Z4908,Z600,Z600⟩,⟨(R u93 Z1532 93),(R Z5713 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u64 Z2447 64),Z6773,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3467,Z7630,Z3467,Z3467⟩⟩,⟨⟨Z979,(R (R Z5124 u60 60) u124 124),Z979,Z979⟩,⟨Z1828,(R Z5868 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6930,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25968 ok25968)
