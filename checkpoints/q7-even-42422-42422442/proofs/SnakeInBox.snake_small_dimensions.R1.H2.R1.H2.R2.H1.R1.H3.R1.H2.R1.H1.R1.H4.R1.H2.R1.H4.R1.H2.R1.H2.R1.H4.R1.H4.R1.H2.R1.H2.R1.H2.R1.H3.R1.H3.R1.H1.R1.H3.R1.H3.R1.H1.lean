import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s34422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 120958896808076) (lf 94567664025616) (lf 120958896808076) (lf 120958896808076)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 135251071254566) (lf 7449944167) (lf 7449944167))) (node (node (lf 40134926016521) (lf 810727101253836816) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378440712) (lf 8264925054926368129048) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 81372987424776) (lf 110514274869385) (lf 110514274869385)) (lf 16175194347)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 98966515908636) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 9076842994153359736840) (lf 132505178546321) (lf 132505178546321)) (lf 1908953)) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772715033) (lf 8265105202209998159902) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 8855301925681393827856) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 127556637229126) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803498022609030) (lf 783709902542848024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771269) (lf 91268592222216) (lf 14832771269) (lf 14832771269)) (lf 1657386792662138960)) (node (node (lf 1224988445433233416) (lf 109962102112296) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93089501971846011145191444) (lf 123155772080156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 118756785979406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1843393)) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 963869282075574312) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 1769560) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277107))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 8855139800492854706200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503794375) (lf 8855446060660679245876) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 8560172056890246201400) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887652997286160605194) (lf 878288799225069596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1062952877763674252) (lf 6715326497336932417564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966988943) (lf 6789149491433807593480) (lf 14966988943) (lf 14966988943)) (lf 2007157)) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 6715389548831227346974) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 7969822183543728963604) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)) (node (node (lf 31337759285257) (lf 7895891089861657165840) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 1080987063388209192) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 118760544075846) (lf 1990885) (lf 1990885)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 10200875032) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 8265105220901695832128) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177963) (lf 8560262142076933308496) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988677) (lf 13087506460) (lf 11610988677) (lf 11610988677)) (node (lf 131404458745999) (lf 7379472334386467536924) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756624) (lf 7674728314962298044424) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16577781975)) (node (node (lf 99516071190661) (lf 878307492533633076) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 8855247890182446678046) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 108861718052886) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3408153)) (node (node (lf 828746454143238280) (lf 6715326490739862650896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 101166076067876) (lf 7047258149) (lf 7047258149)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 1288081172555022350) (lf 7084333429808762830864) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223028284) (lf 8855256906177794457646) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 108863999754296) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605869320014209030) (lf 9664225296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3020251147) (lf 7379508360984463310872) (lf 3020251147) (lf 3020251147)) (node (lf 114912455598217) (lf 7674512142180183867400) (lf 114912455598217) (lf 114912455598217)) (lf 16175194287)) (node (node (lf 10671480971) (lf 1008893184392323102) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 7084369465202851627036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 1146892) (lf 16309182611) (lf 16309182611)) (lf 1108019664322756792)) (node (node (lf 100615582834835) (lf 1008911876090257472) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953443865) (lf 900814488306286632) (lf 35737953443865) (lf 35737953443865)) (node (lf 6376054815) (lf 127554355527716) (lf 6376054815) (lf 6376054815)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 7379562419573154644020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 130855843250256) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 900803493190197272) (lf 5033287691) (lf 5033287691)) (node (lf 11068316684945203691532) (lf 8265042148516679974936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906611397) (lf 108860778528776) (lf 15906611397) (lf 15906611397)) (lf 16175194345)) (node (node (lf 79724190736521) (lf 117658683621416) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447573) (lf 8855446047466539712540) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 7674521155976508391444) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 16107044931) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 1008906378532012072) (lf 417835) (lf 417835)) (node (lf 15101305049) (lf 1998964) (lf 15101305049) (lf 15101305049)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3342709) (lf 11074117765) (lf 11074117765)) (node (lf 25841275035655) (lf 6715326495137909162008) (lf 25841275035655) (lf 25841275035655)) (node (lf 15503909063) (lf 8265042165009354391606) (lf 15503909063) (lf 15503909063)) (node (lf 7449960491) (lf 8560181070686570725444) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940491) (lf 774708756574732316) (lf 9731940491) (lf 9731940491)) (node (lf 25841409253391) (lf 8264852999531353325596) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845455) (lf 107761266884616) (lf 16040845455) (lf 16040845455)) (lf 16443662517)) (node (node (lf 1220629) (lf 1080958479508570156) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054346977304) (lf 90170020102166) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3326223)) (node (node (lf 10330428896601853558792) (lf 6346382602065745772560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 7895990184446622285868) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 118761215164496) (lf 1990887) (lf 1990887)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 6641602569237720039448) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 8707908156658962727000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17043571204107) (lf 1080953531236483100) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664260750) (lf 8855211860285916020764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974481) (lf 7674737322161552801800) (lf 1974481) (lf 1974481)) (lf 1112522164304265398)) (node (node (lf 810733705035423890) (lf 12080144436) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7010591510958326464662) (lf 7896026205547059920926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 130851950936086) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 972878684850667656) (lf 774698303698042896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 7084360451406527102992) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559225) (lf 109962840309806) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 129754720993336) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 702645107102547992) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 8855247886883911794712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906121) (lf 82472499068936) (lf 128107668906121) (lf 128107668906121)) (lf 1974385)) (node (node (lf 11745222791) (lf 94568939094056) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 7379562406379015110684) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 114358605185036) (lf 48934106587159) (lf 48934106587159)) (lf 208914457788476)) (node (node (lf 118208171548823) (lf 963880277192015939) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 819750793317302312) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321375) (lf 107763280150566) (lf 15101321375) (lf 15101321375)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 6346382606463792283672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907571875973) (lf 8855301945472603127860) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282128667113555558440) (lf 135254426697816) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 93468018966667) (lf 10201096216) (lf 93468018966667) (lf 93468018966667)) (node (lf 11068532865973856010252) (lf 131951596797976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129757137731780) (lf 129751499767816) (lf 129757137731780) (lf 129757137731780)) (lf 16175145169)) (node (node (lf 936828446616682632) (lf 131952334995496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 864777994169024542) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 118757188632596) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 1080981571400237142) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 1008911876090232872) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 127555697705016) (lf 843877) (lf 843877)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 7895918115857467949080) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 130857723322538) (lf 7969930297422576746566) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 86321394720901) (lf 878300893853155356) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852390) (lf 900805692213231644) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130856783577230) (lf 127552476479496) (lf 130856783577230) (lf 130856783577230)) (lf 7986896983)) (node (node (lf 29139004497941) (lf 11677319203) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 114359276273686) (lf 15101272279) (lf 15101272279)) (lf 3490065)) (node (node (lf 10330573028832560971784) (lf 7084252365015470014480) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 98967589650476) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 129756868477016) (lf 1925315) (lf 1925315)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 7895981166252251250712) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (lf 1957999)) (node (node (lf 25840603750407) (lf 774708756708950046) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 7379481341585722294300) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 9076689871766028861448) (lf 14027399313) (lf 14027399313)) (lf 2023609)) (node (node (lf 1237015) (lf 1080971125033140276) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8265006123018195828766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 7674674279463350894614) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 1279072873654419468) (lf 864770297587630096) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516127) (lf 8855446056262632734764) (lf 516127) (lf 516127)) (node (lf 15638241477) (lf 101166210285606) (lf 15638241477) (lf 15638241477)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 122058542669966) (lf 7379517363785671557136) (lf 122058542669966) (lf 122058542669966)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 114362363281476) (lf 15638257831) (lf 15638257831))) (node (node (lf 684626317392527492) (lf 89620398538776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 8264961083723387158552) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 7674521149379438624776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722695761)) (node (node (lf 9346855575561) (lf 107214463729704) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 8855301932278463594524) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 118756785979406) (lf 65426781003799) (lf 65426781003799)) (lf 210014103650366)) (node (node (lf 100615985488019) (lf 14362001443) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 963865983540641832) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1507384) (lf 1843297) (lf 1843297)) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 7084252369413516525592) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 123157382692916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 130857722298476) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559941) (lf 1080947480969109528) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 711654505716105244) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137633420) (lf 6789140484234552836104) (lf 129757137633420) (lf 129757137633420)) (lf 7986896947)) (node (node (lf 1543675923) (lf 878300894926897196) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1008893184392364062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 101165002326036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 48929945346069) (lf 6641512492847125954576) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466222563498) (lf 15033172008) (lf 104466222563498) (lf 104466222563498)) (node (lf 942147) (lf 118760409858116) (lf 942147) (lf 942147)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 783709901133512728) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194661) (lf 8560262136579375169606) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537279629) (lf 900827138327379996) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971431) (lf 1080949679992406044) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 7674674271766769500168) (lf 53331750363153) (lf 53331750363153)) (lf 7986667575)) (node (node (lf 99516071190675) (lf 1008901984982138926) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 7379508364282998194206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 135249997512726) (lf 14564384921) (lf 14564384921)) (lf 3293461)) (node (node (lf 119307280507017) (lf 711647908646338576) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 91270471270436) (lf 1876069) (lf 1876069)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 89619861667856) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 6715398552731947221016) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 76974940848136) (lf 57730333745161) (lf 57730333745161)) (lf 7584210991)) (node (node (lf 9731956875) (lf 878307491057238046) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 8855220867485170778140) (lf 7717969971) (lf 7717969971)) (node (lf 16174948553) (lf 9076734907762302648328) (lf 16174948553) (lf 16174948553)) (lf 2007257)) (node (node (lf 47832447000599) (lf 1008913531129298998) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813353) (lf 8855337962174994251806) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843421) (lf 8560226081394077073430) (lf 1843421) (lf 1843421)) (lf 3522847)) (node (node (lf 103914386137229) (lf 1080943082922639376) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 98967723868206) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 118758396592166) (lf 16443547845) (lf 16443547845)) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 990895282651824268) (lf 8855211853688846254096) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1441187619047702584) (lf 100067235512366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 7969822193439333613606) (lf 7986815079) (lf 7986815079))) (node (node (lf 40134926082057) (lf 900827137522073616) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940896786378424328) (lf 8855220865286147522584) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107668906183) (lf 81372987424776) (lf 128107668906183) (lf 128107668906183)) (lf 132507192090799)) (node (node (lf 10671497359) (lf 13087522846) (lf 10671497359) (lf 10671497359)) (node (lf 12282388627) (lf 7896017197248293535772) (lf 12282388627) (lf 12282388627)) (node (lf 12470512451469747699730) (lf 78074720927756) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1908921)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 8855401012569777553438) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 108862657576996) (lf 794719) (lf 794719)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 109960827043856) (lf 417827) (lf 417827)) (node (lf 1459221259681833026) (lf 100067638165556) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577781927) (lf 118761215164496) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609028) (lf 878297595049787416) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403964965) (lf 8855301930079440338968) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366541) (lf 1114120) (lf 14027366541) (lf 14027366541)) (lf 1657386792527921232)) (node (node (lf 1225023080250851340) (lf 109964249595944) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973740197) (lf 131951865233436) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 127552879132686) (lf 119311441748167) (lf 119311441748167)) (lf 16107962560)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 1008905279020367912) (lf 499755) (lf 499755)) (node (lf 1585320401323098192) (lf 1900648) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326259))) (node (node (node (lf 11074084997) (lf 3228021) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 711652306692849688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 105565330604086) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 8560226100085774745656) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997286160605188) (lf 89620666974236) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 7969741112153366380552) (lf 16040730767) (lf 16040730767)) (lf 7852679221)) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 7084324430306089467934) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348761) (lf 7674737328758622568468) (lf 53332287348761) (lf 53332287348761)) (lf 3326221)) (node (node (lf 48929945329673) (lf 8855121781696298680336) (lf 48929945329673) (lf 48929945329673)) (node (lf 532541) (lf 6641611587432091074604) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 127556637229126) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 1008889885857480728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 8855401031261475225664) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 8707836094666878156880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611119757) (lf 963856087935901724) (lf 11611119757) (lf 11611119757)) (node (lf 855780147877691534) (lf 94568469331996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078722576) (lf 7969876220142187741192) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16577781943)) (node (node (lf 99516339626117) (lf 900827139937992756) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7084369466302363254814) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 114359276273686) (lf 778333) (lf 778333)) (lf 3424537)) (node (node (lf 972861642219094152) (lf 7084261372214724771856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 8265006130714777223212) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 108862657576996) (lf 7852630117) (lf 7852630117)) (lf 3260753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081174635470870) (lf 95667175669776) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028280) (lf 105564793733166) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449927719) (lf 114361557975096) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869320014209028) (lf 13087408144) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7181017131) (lf 98966247473176) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 7969660047360073564168) (lf 119310502109321) (lf 119310502109321)) (lf 16040943791)) (node (node (lf 11745222795) (lf 1008893184392585246) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 1089988771729391762) (lf 114358605185036) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 208914994790492)) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 11543085096) (lf 106115288719541) (lf 106115288719541)) (node (lf 778271) (lf 129753378816036) (lf 778271) (lf 778271)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 105565196386356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129453998121) (lf 127557845188696) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 8855337958876459368472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14832672909) (lf 114358336749576) (lf 14832672909) (lf 14832672909)) (lf 16175194321)) (node (node (lf 114908697043081) (lf 123151745089571) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859493557) (lf 774706000279437342) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 7969669061156398088212) (lf 135804116164807) (lf 135804116164807)) (lf 3260675)) (node (node (lf 7896026205551489900690) (lf 16107724912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1414164371881738282) (lf 900825483422728232) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305041) (lf 2015350) (lf 15101305041) (lf 15101305041)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3162487) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 7084261376612771282968) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036103) (lf 117659958689846) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 7969930296323065118788) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 878296495806578716) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810447) (lf 8855148809891132719132) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783577286) (lf 108860778528776) (lf 130856783577286) (lf 130856783577286)) (lf 16443547829)) (node (node (lf 15944596496403) (lf 810743601377476654) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 6715398556030482104350) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854838808) (lf 1228822) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3408145)) (node (node (lf 10330573011789929414664) (lf 6420169578360718196752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 8264925065921484406828) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 127557308317776) (lf 1892547) (lf 1892547)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 6715389545532692463640) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (lf 16175177901)) (node (node (lf 17043571204103) (lf 1080971123422527516) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712273) (lf 7969885227341442498568) (lf 1712273) (lf 1712273)) (lf 2023669)) (node (node (lf 810731505810817156) (lf 963877534721294388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 134150485868566) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 972878684850651272) (lf 783705503087001616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516151) (lf 131952938975276) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 135250937036836) (lf 6778560549) (lf 6778560549)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 104464276177038) (lf 7379508356586416799760) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115624304824) (lf 8265042160611307880494) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214782563847118569510) (lf 134152767569976) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 84122371432581) (lf 702645109250031640) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745468587) (lf 7084369463003828371480) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 6789077433839769534472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946281)) (node (node (lf 11745353871) (lf 107213926793256) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 105563585773596) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 82472901722126) (lf 65426915254343) (lf 65426915254343)) (lf 1711431637323710524)) (node (node (lf 100615582834823) (lf 963880284506996808) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 864786790262095912) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 114360350015526) (lf 1827031) (lf 1827031)) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 109963242962996) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960348811304) (lf 129757942218856) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8265105198911463276568) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960239304844) (lf 134149546344456) (lf 120960239304844) (lf 120960239304844)) (lf 1085498367919587536)) (node (node (lf 114358941237388) (lf 131954482479144) (lf 114358941237388) (lf 114358941237388)) (node (lf 6936804533563976614036) (lf 900806791724859422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 127553281785876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375365)) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 13422362664) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 129754720993336) (lf 827459) (lf 827459)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628003266567) (lf 8264852997332330070040) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 8560226107782356140102) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 819740898585133084) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328842320922066958) (lf 10469310492) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130856783495310) (lf 135249057988616) (lf 130856783495310) (lf 130856783495310)) (lf 7986896951)) (node (node (lf 29139004465157) (lf 11678277678) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 8264925058224903012382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509721) (lf 118757322850326) (lf 123709622509721) (lf 123709622509721)) (lf 3522833)) (node (node (lf 84122774184073) (lf 7379400270195359711248) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 130856380121176) (lf 1925283) (lf 1925283)) (lf 3539273))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 8264916047727113371672) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 131956428636256) (lf 57730333810761) (lf 57730333810761)) (lf 7584211051)) (node (node (lf 9961448974183116652550) (lf 783715955963707422) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187603) (lf 95667980976156) (lf 3557187603) (lf 3557187603)) (node (lf 15101206673) (lf 7969930263337716285448) (lf 15101206673) (lf 15101206673)) (lf 16577798361)) (node (node (lf 17044108140563) (lf 12215148598) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 8855301933377975222302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 7969822184643240591382) (lf 794717) (lf 794717)) (lf 3440927)) (node (node (lf 1279072875734867988) (lf 900799095143464976) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953575607) (lf 6715425586424339398702) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 107763280150566) (lf 15638241445) (lf 15638241445)) (lf 3293529)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 999903581552427150) (lf 100065222246416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 118760409858116) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379382255801213173892) (lf 83567380332568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 8855256894083166552088) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 7969669054559328321544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13577312605488510992464)) (node (node (lf 44531361898509) (lf 100066497314856) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 65427317907479) (lf 135249460641806) (lf 65427317907479) (lf 65427317907479)) (lf 1720439936224313406)) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 1008901980485435432) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738600517712) (lf 1605700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457327))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 85772107743256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 131953475846196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 134156257230956) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957921293) (lf 1080953530968047640) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 6346391615862070296604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730823) (lf 7969732104954111623176) (lf 16040730823) (lf 16040730823)) (lf 16577880275)) (node (node (lf 3422724115) (lf 819749701120606252) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 1080950779504033822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 118757188632596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 31337759301641) (lf 7084234350616960499728) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 16107044904) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 127556503011396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 810731499300388888) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 117660629778496) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584194605) (lf 8707836089169320017990) (lf 7584194605) (lf 7584194605))) (node (node (lf 11611021453) (lf 10469269532) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 6420241642551826022428) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843385361) (lf 7969822176946659196936) (lf 62127843385361) (lf 62127843385361)) (lf 13798700558169410289718)) (node (node (lf 99516339626131) (lf 1008913530592428078) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 90170020102166) (lf 15101272265) (lf 15101272265)) (lf 3162391)) (node (node (lf 101715094446217) (lf 6346391609265000529936) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 6789149506826970382372) (lf 7315726437) (lf 7315726437)) (lf 3342667))) (node (node (node (lf 1122313) (lf 107212047712272) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 7084333434206809341976) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 5534662808028219293704) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960495)) (node (node (lf 87420906365063) (lf 900806791725080606) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 6715425576528734748700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027399313) (lf 8560262102494514708488) (lf 14027399313) (lf 14027399313)) (lf 2007225)) (node (node (lf 30238650327059) (lf 900827140743299136) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 117658348077086) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 91270471270436) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 103364630315148) (lf 6420241635954756255760) (lf 103364630315148) (lf 103364630315148)) (node (lf 12819292319) (lf 7896017207143898185774) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 127554489745446) (lf 16443547813) (lf 16443547813)) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3473761) (lf 548871) (lf 548871)) (node (lf 1302559) (lf 6641611572038928285712) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 7896026214343152943150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 8560118003799113007142) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605864921497911300) (lf 9663963152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 6715425574329711493144) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 6789068426640514777096) (lf 119310502125705) (lf 119310502125705)) (lf 16175194343)) (node (node (lf 11745239183) (lf 963857187447529502) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 8264952078723155656732) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 90169349013516) (lf 16309215443) (lf 16309215443)) (lf 1777849)) (node (node (lf 84023517546404981246148614) (lf 963877535526600768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 8855446048566051340318) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 114360215797796) (lf 6510338079) (lf 6510338079)) (lf 3375401))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 7896107262643771342864) (lf 1351843) (lf 1351843)) (node (lf 1459205866317692932) (lf 8264961099116549947444) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15503777959) (lf 127557308317776) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 810731499300347928) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 109961363914776) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832771213) (lf 101164197019656) (lf 14832771213) (lf 14832771213)) (lf 132507192107241)) (node (node (lf 1225023080250851336) (lf 1335336) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 8265105201110486532124) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 82473304375316) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 118209782145159) (lf 16107044899) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 1080962874132037672) (lf 516147) (lf 516147)) (node (lf 15101321433) (lf 1933420) (lf 15101321433) (lf 15101321433)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 6346391613663047041048) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 7674737355146901635140) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 107212853018652) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 86871887822876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966907023) (lf 8560036922513145774088) (lf 14966907023) (lf 14966907023)) (lf 7852564533)) (node (node (lf 14161207443) (lf 1008900880973791267) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287234073) (lf 8560181044298291658772) (lf 53332287234073) (lf 53332287234073)) (lf 3162383)) (node (node (lf 48932092846101) (lf 5829873768000938803216) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 6715398563727063498796) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 129755660517446) (lf 1876131) (lf 1876131)) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1080947480969150488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 8855446067257749012544) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 8707908152260916215888) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 963856087936163868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 7895981168451274506268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712329) (lf 8560172030501967134728) (lf 1712329) (lf 1712329)) (lf 16577650871)) (node (node (lf 6641530511650192507012) (lf 12080021539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 7379517371482252951582) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 118757322850326) (lf 761939) (lf 761939)) (lf 3375389)) (node (node (lf 972878684850667668) (lf 86871082516496) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532543) (lf 109962706092076) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 118758262374436) (lf 7315693605) (lf 7315693605)) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 1288081174635470862) (lf 8855220860888101011472) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223011896) (lf 7896071250339426730030) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798663) (lf 118759604551736) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154468875) (lf 7896017195049270280216) (lf 3154468875) (lf 3154468875)) (node (lf 128106595131529) (lf 8559955857719852957704) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023)) (node (node (lf 96217938911367) (lf 1080953531370700830) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 7896026204447548293148) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 127552744914956) (lf 1761367) (lf 1761367)) (lf 208914994790460)) (node (node (lf 87421443301511) (lf 13422362691) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 963864884028997672) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 1359910) (lf 15101321431) (lf 15101321431)) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 5829873772398985314328) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 7896071253637961613364) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 129756868477016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 10200834072) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 117657945423896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15906414733) (lf 118756383326216) (lf 15906414733) (lf 15906414733)) (lf 16175177961)) (node (node (lf 79724123619464) (lf 123156241842216) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 783713199668396062) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1212436) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 1008923970718318659) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 12885426216) (lf 1564861) (lf 1564861)) (node (lf 15101272273) (lf 114361557975096) (lf 15101272273) (lf 15101272273)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3211639) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546759) (lf 7379409281792660979736) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023044231) (lf 123157516910646) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246859) (lf 878297595318222876) (lf 10537246859) (lf 10537246859)) (node (lf 61026049777679) (lf 783712100156768284) (lf 61026049777679) (lf 61026049777679)) (node (lf 122059750949006) (lf 114358336749576) (lf 122059750949006) (lf 122059750949006)) (lf 134706416615604)) (node (node (lf 29139004465171) (lf 900815587817930787) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 7379481342685233922078) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691792317210438467608) (lf 101165136543766) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3440913)) (node (node (lf 10330573028832560988180) (lf 6641530507245635469328) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 8855220876281263800364) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 129756331606096) (lf 1892515) (lf 1892515)) (lf 3162439))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 7084324427007554584600) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 8265105225299742343240) (lf 57730333745221) (lf 57730333745221)) (lf 15906676909)) (node (node (lf 25840603766799) (lf 89620801191966) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 8560181037701221892104) (lf 15101206729) (lf 15101206729)) (lf 2023657)) (node (node (lf 810733704834072708) (lf 1008913530995081268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 8855256897381701435422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 135249997512726) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 1286173) (lf 810727101253877776) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 8265105209906579554348) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 7969822192339821985828) (lf 15906709733) (lf 15906709733)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 122056462221454) (lf 98965710602256) (lf 122056462221454) (lf 122056462221454)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 135252279214136) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 711652308504789016) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 100065759117336) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 7231799291609604079624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856946257)) (node (node (lf 6420178585566483398790) (lf 95668450738216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412501) (lf 7896071240443822080028) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 1163278) (lf 48934106488855) (lf 48934106488855)) (lf 210014640652350)) (node (node (lf 118207768879239) (lf 1008916280780783688) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 900815587817930792) (lf 12416639129) (lf 12416639129)) (node (lf 14967038111) (lf 118758396592166) (lf 14967038111) (lf 14967038111)) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 6641530511643681980440) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 8855337974269622157364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960214593576) (lf 130857453863016) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 15944059559947) (lf 963853888912646168) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125925) (lf 8855401009271242670104) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332327052) (lf 6125057697579801018376) (lf 129756332327052) (lf 129756332327052)) (lf 7986913395)) (node (node (lf 114358941237384) (lf 783720904101576748) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424759972) (lf 10603528222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 90169885884436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 13745439023113) (lf 684626310882066448) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 1080973869248479272) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 108864805060676) (lf 843843) (lf 843843)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 8855148807692109463576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964805) (lf 8855446061760190873654) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194667) (lf 8707800060372300988486) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731940485) (lf 878301993364799516) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852366) (lf 963856087935942684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 7231952413996934955016) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 10182836929063844724740) (lf 963865983540641827) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 8855220868584682405918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 127553416003606) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 119307280507029) (lf 85771570872336) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559197) (lf 8855247897879028072492) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 134154915053656) (lf 1990851) (lf 1990851)) (lf 3195211))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 8855211858086892765208) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 8855446079352376918102) (lf 48933703852041) (lf 48933703852041)) (lf 7584211047)) (node (node (lf 87420906365067) (lf 878297595452440606) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717953587) (lf 7895990175650529263644) (lf 7717953587) (lf 7717953587)) (node (lf 16174948497) (lf 8560226073697495678984) (lf 16174948497) (lf 16174948497)) (lf 16577667257)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 7674728322658879438870) (lf 6510321693) (lf 6510321693)) (lf 3473695)) (node (node (lf 1279072875734867980) (lf 9664004112) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953575599) (lf 7084360467899201519662) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 108862791794726) (lf 15906676933) (lf 15906676933)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 7379562399781945344016) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 774702701744513048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 105563317338136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443753096) (lf 8559964864919107715080) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1657386792662171752)) (node (node (lf 44531361898505) (lf 105564055535656) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 8855337961075482624028) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 101164599672846) (lf 65426780905495) (lf 65426780905495)) (lf 1974497)) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 864790088797028392) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348696) (lf 1622086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506479))) (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1026919682631049378) (lf 7895909108658213191704) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504384708614) (lf 8265105214304626065460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 135255903092846) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957888517) (lf 1080971123154092056) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674276) (lf 6420178592157042720796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027382927) (lf 8560027915313891016712) (lf 14027382927) (lf 14027382927)) (lf 16309182643)) (node (node (lf 10134659219) (lf 900827139401121836) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 127553281785876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 48929945346057) (lf 7379382255796850196496) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 1008923970718318632) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 129755526299716) (lf 1892581) (lf 1892581)) (lf 3473729))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 127005338427527) (lf 864774695634141208) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 123158187999296) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 8707908146763358076998) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 6641602571436743295004) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192721) (lf 8560117987306438590472) (lf 62128917192721) (lf 62128917192721)) (lf 16577880279)) (node (node (lf 86321931657349) (lf 1080971124630487086) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 7896017198347805163550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272217) (lf 91269531746326) (lf 15101272217) (lf 15101272217)) (lf 3277079)) (node (node (lf 119307280490633) (lf 6420178585559972954128) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 7969741127546529169444) (lf 7852597349) (lf 7852597349)) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 774708755769425936) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920724715757726105608) (lf 95667712540696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485861384) (lf 78074452492296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927727)) (node (node (lf 96216999387271) (lf 900827138461597726) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 8707836055084459556872) (lf 15101206673) (lf 15101206673)) (lf 16443580633)) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558569) (lf 123155906297886) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810589) (lf 1343524) (lf 1810589) (lf 1810589)) (lf 3195173)) (node (node (lf 120956816359564) (lf 6641602564839673528336) (lf 120956816359564) (lf 120956816359564)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 129753513033766) (lf 15369543845) (lf 15369543845)) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 1288063580368977934) (lf 6715398548333900709904) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 8264961095818015064110) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 107764488110136) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869319544422404) (lf 10939924496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 7305577260705321746440) (lf 128106595147913) (lf 128106595147913)) (lf 132507192058031)) (node (node (lf 96217938911371) (lf 963857187447791646) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 8855247889082935050268) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 91268860657676) (lf 14430134419) (lf 14430134419)) (lf 15638143161)) (node (node (lf 87421443301523) (lf 1008911880586788928) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 819749693805658152) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 118758262374436) (lf 778327) (lf 778327)) (lf 3457321))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 8855256909476329340980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 129756331606096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 878307490654584856) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 7896107267041817853976) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513037) (lf 107761266884616) (lf 15906513037) (lf 15906513037)) (lf 16175194349)) (node (node (lf 1225023080250834952) (lf 1597480) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 103916265447589) (lf 8855401011470265925660) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 6789077440436839301140) (lf 122610110881943) (lf 122610110881943)) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 16107462768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516139) (lf 864791188308672552) (lf 516139) (lf 516139)) (node (lf 15101321425) (lf 1949806) (lf 15101321425) (lf 15101321425)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 6641539518842936737816) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 109963377180726) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960523) (lf 7969885260326791331908) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743115) (lf 774704900767768604) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 101164197019656) (lf 16040648847) (lf 16040648847)) (lf 1675403390463279156)) (node (node (lf 945853788350218387) (lf 1008900885470511148) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346977352) (lf 8560226080294565445652) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3244303)) (node (node (lf 48932092846089) (lf 702640709391581200) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 95669054717996) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 135253218738246) (lf 1925351) (lf 1925351)) (lf 3195205))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 6420241640352802766872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177957) (lf 9076843033735778336848) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 8264916049926136627228) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843409) (lf 8707745983091911983112) (lf 1843409) (lf 1843409)) (lf 135805995245751)) (node (node (lf 702645114753925252) (lf 12080930868) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968320663) (lf 100066161770526) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154291384394) (lf 127553416003606) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3391773)) (node (node (lf 7969822186296669536392) (lf 8855148803294062952464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 127554355527716) (lf 7852564549) (lf 7852564549)) (lf 3277139)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777367054) (lf 6715425569931664982032) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 8265006131814288850990) (lf 12953575609) (lf 12953575609)) (node (lf 7986798631) (lf 127555697705016) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499207) (lf 1080971122617221136) (lf 110510650499207) (lf 110510650499207)) (node (lf 7181033515) (lf 8264952076524132401176) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 82472499068936) (lf 128107132035209) (lf 128107132035209)) (lf 1080995317913796782)) (node (node (lf 10671480967) (lf 1080971123556745246) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 8264961085922410414108) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 129751768203276) (lf 65426915254355) (lf 65426915254355)) (lf 208914994659388)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 1008900880973791272) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 101166210285606) (lf 1843423) (lf 1843423)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 702645107438092312) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 108807456308923179341512744) (lf 134154915053656) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 10939990040) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 123155503644696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906611341) (lf 127552476479496) (lf 15906611341) (lf 15906611341)) (lf 16175177937)) (node (node (lf 936828446616682632) (lf 123158389325864) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 810734797835272222) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 101165002326036) (lf 135804653068439) (lf 135804653068439)) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 1080981565829988387) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 963875879145439272) (lf 1548467) (lf 1548467)) (node (lf 1013431976714764496) (lf 118759604551736) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199943) (lf 86871619387416) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 131953610063926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 8560262135479863541828) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 810733698323603484) (lf 11610988683) (lf 11610988683)) (node (lf 11142112669538808283150) (lf 864776894657396764) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130855843971214) (lf 118756383326216) (lf 130855843971214) (lf 130855843971214)) (lf 2023543)) (node (node (lf 15944596496389) (lf 900827139535339566) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424633258007) (lf 95668115193886) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509769) (lf 108861718052886) (lf 123709622509769) (lf 123709622509769)) (lf 3457297)) (node (node (lf 10330573028832560988168) (lf 6715317483540607893520) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 7084360466799689891884) (lf 499741) (lf 499741)) (node (lf 1990891) (lf 127557845188696) (lf 1990891) (lf 1990891)) (lf 3375433))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 94568200896536) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (lf 1080994218402152620)) (node (node (lf 25840603750411) (lf 107212987236382) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 8707754990291166740488) (lf 16174948553) (lf 16174948553)) (lf 2023641)) (node (node (lf 810733705035423876) (lf 1080962877555081268) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14899970258) (lf 7305739397988488773654) (lf 14899970258) (lf 14899970258)) (lf 3359007)) (node (node (lf 1279055281468375052) (lf 819734300642836496) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 516143) (lf 8855401020266358947884) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 8560118002699601379364) (lf 16443580645) (lf 16443580645)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 122058542669974) (lf 8855247882485865283600) (lf 122058542669974) (lf 122058542669974)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 108864805060676) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 878288798956634136) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 7896026202248525037592) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 7305586267904576503816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913489)) (node (node (lf 1187857) (lf 98966985670696) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 8265006121918684200988) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254295) (lf 101164599672846) (lf 65426915254295) (lf 65426915254295)) (lf 210014640521278)) (node (node (lf 118209782161559) (lf 1080973874818842696) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 11677319208) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 127554489745446) (lf 1826975) (lf 1826975)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 6715317487938654404632) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858498) (lf 117659824472116) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145191) (lf 135255500439656) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888523) (lf 963853888912908312) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 8855446045267516456984) (lf 130304812884133) (lf 130304812884133)) (node (lf 129757137731724) (lf 90169080578056) (lf 129757137731724) (lf 129757137731724)) (lf 7852679219)) (node (node (lf 114358941221000) (lf 810742501865848876) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424759956) (lf 963857187447570462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 91269397528596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 31337759301653) (lf 6420151563962208682000) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 14362001448) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 114362363281476) (lf 843811) (lf 843811)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 774702701744554008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 9076734941847163109446) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 878307490923020316) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 1008892084880736284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192777) (lf 7305739390291907379208) (lf 62128917192777) (lf 62128917192777)) (lf 7986798647)) (node (node (lf 86321931657363) (lf 963877534318641198) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 7084360459103108497438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 130851950936086) (lf 119311441666201) (lf 119311441666201)) (lf 3277077)) (node (node (lf 101715094462601) (lf 8855139796094808195088) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 135255768875116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363))) (node (node (node (lf 13355901063) (lf 878288798419763216) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 6641611576436974796824) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (lf 62129856897071)) (node (node (lf 96216999387275) (lf 878301993499017246) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405331) (lf 8264925057125391384604) (lf 3691405331) (lf 3691405331)) (node (lf 15101206729) (lf 8707800026287440527368) (lf 15101206729) (lf 15101206729)) (lf 2007273)) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 8265042151815214858270) (lf 35737953558581) (lf 35737953558581)) (node (lf 761885) (lf 8560172038198548529174) (lf 761885) (lf 761885)) (lf 3490079)) (node (node (lf 10478164998020038557708) (lf 963849490866176016) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575583) (lf 7379508373079091216430) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 114360350015526) (lf 15906676901) (lf 15906676901)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 118760544075846) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 783709901133471768) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 1486246156182241290) (lf 90169080578056) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1657386792662171728)) (node (node (lf 44531361882121) (lf 107215269134376) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 117658213859356) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 114358739402766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1974465)) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992472) (lf 12080021544) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348688) (lf 1704016) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8264843990133075312664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430052551) (lf 8855401024664405458996) (lf 14430052551) (lf 14430052551)) (node (lf 16175145161) (lf 7674728341350577111096) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887652990688889487364) (lf 711654507528044572) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845521) (lf 91268592222216) (lf 16040845521) (lf 16040845521)) (lf 1108019665060905138)) (node (node (lf 12013707411) (lf 11543085091) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7674674278363839266836) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 48932092846103) (lf 83572547584016) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575917) (lf 1080981565829988392) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 114362497499206) (lf 1925349) (lf 1925349)) (lf 3506497))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 900803493189976088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 131954281152576) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429734148749317144620) (lf 9076843028238220197958) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537246853) (lf 10469531676) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884049936) (lf 7305793433487435923464) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 16577880247)) (node (node (lf 99516339658901) (lf 864790088797028387) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091751) (lf 8264952079822667284510) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564270233) (lf 101165136543766) (lf 14564270233) (lf 14564270233)) (lf 3326231)) (node (node (lf 119309428007049) (lf 6641539514444890226704) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592311) (lf 105564659515436) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181)) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 878296495001272336) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440740) (lf 7895990173451506008088) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119310502125765) (lf 5534689829625983565832) (lf 119310502125765) (lf 119310502125765)) (lf 13503521126143666995246)) (node (node (lf 9731956871) (lf 10603487262) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 8707908112678497615880) (lf 16174948497) (lf 16174948497)) (lf 16443449529)) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558553) (lf 131951999451166) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 101166076067876) (lf 1826911) (lf 1826911)) (lf 3260709)) (node (node (lf 120958896808084) (lf 7084324422609508073488) (lf 120958896808084) (lf 120958896808084)) (node (lf 864796144030826654) (lf 8855247898978539700270) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041038983332) (lf 134151559610406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p34422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac1d588090f6110ee10f84170f021f3412b843b067e14340d64f2d8b2613323afc6db1f1a1d7a318cf2d0c613bb611383671dd90d8e11383630c4609827dac59709953d962be8f649f671e242014439843e095a043c605087100b601681c3010d3ec6085802890471cfc411862e9f5f04e40dc81848f071e0c2dd87b5102d3eb6262856e9f57107c03b8531089d3ea6321880f8cfe16ec4168859101d0226137805901113e9e428883310613c161f2884d8b063c12003c6090c861b6c426885310b21ed4407875f0b76001c0c2474590ae1d12417c84f105d3e660ee8f988f5b21a43d683aa9f4b1ed43af4fa383ba010404d4edb844e3b6a044c60f01121ad436d8f8d0f053e86372836e9f3f074c04f4f9d808202627cdc3d305753e66020809e9f2f1b9429c4435883a10d27cac3b105c510a601c8139085206143e2875b90ae1d6a7c9c3490db5022610f80889f23190c32f4f8f895615ba7c6c7b510a53cf642c880f0b7509961138264909720fc045c857109502263078f3c80030224000808a9f171d9c3b84f8985360ee2792c4c7026907e60fc816c806300c479245278b9e1a3a292c5270a4a15ba7c3c6311e3a206a792c4150bce10a229dc41f09023c9229cc5390ada14ea751c41d1d453e160ec8f8380d2027a1b8c62100da113a1b7c36f07660dc23a3c84f0e8d3e062ea85c90a52113a7bfc011001a069a7bec00d03511d76419875c9ef71244050433d89e63c5a19cc33d075e0ce27bcc58307e23dde38b8f759d0e082a7b9c593087e14ca7b8c58d0b5d3b6e03c8eda9edf06442ca8536835f0f0c1e68bce835706bc00c81aa9b133dbc7b88d8904ea36c27b8c27904f635fa7b7ccaf194a09dc64f4cb3990232cc18f8c9e9edb0894024823a9ed70f8c2c28f0a9ed33da46988daf036e354a7b4cf691a5e06fc6924f69838a06e46a64f67827a05927b2c01f019a3aaa7b1c8610f2f20f43cb4f618c0a18c27afc5fd04853d7605580e49eb704240144f59883a17f4121815b019a00a27abc3f906d13d5609e81a88b7f16f42df868e9d333a6416a48238f6a208a7a9c13d02d53d4605581149c53164c2b74e279c4e38a43498e249d7b3af42b74f4f87ea05ba7a6c56909953d2e2c784ca9e9321cc3d9c3ab0f861eca7a3c3571e8b21b43d5c8550f553b7e1fe8ede9e870fd43474f418b2216ba420c85910813cfe114829500513cf61a382569e770fd42094f398036175a308c6110873105c21c48459066211279bc2fd07713c260ec8f089e6b089c30f85d69e670514292850a9e63163c2664f2f80ce02ba796cea110351f963fe87e49e573c743ee4f2985260b8a793c41d09163c9602284348d77175c35d856e9e470f842024f218782101a78fc3c30e191c2e2b9870a9e3b215c3e64f1b9afa368c1368d8c9e3301a404d4427882a177c23484269e2f163c2d740af852602bc08a4f15827a059a789c1910b2a086a752c3fb1d493c2e785859c9e230fa40ba820a9de70f847794f0f878615cc2c08f0d8b3e3c2e2048737900e20243df416f85260ba20b4c7370ee5028e0b4801102dd0286051800d01413c2603480a09e0f141c25e85349e0b167c781c7191e033a143ff476390aa1d8a77fc5f30c813bf611382628eb3089c31282628e5f1cbc3ac4efb86da0bf40b64ef9844e18641314ef7860a0ee277ac2fd06d53bce1e184089dc3215c40d425f844e097a02dc11f00b6015c7704ef1883a089402880288a5b14b42b7477d90b21df209fc13f07711fc641987f09dcf15e427384b28e7b1de42cf873d10151dbe773876e9ddf19c41744eed8c460992133c22704cd050e0a181a69dd704f40d34ee982260ba2773c8690ffd3b9626184c71b7d3b8e3f5859e9dc3367c68a84bd1b393b7e2cb811304313b76113862504cd1f2e0aa87cb0eaf20cc3ab4827909e209a76dc62504c93b663b388008f27217c3c947eb9d2220023f4c8090fd51cde39b87e89daf15f476ac3d504011fbe1e98ebe8f8f1f1c42c87ee9cef15f473b4ed38f8e216440e4e7d8b7639f44124ed18c9619ba767c8670d3d3b3614982e490bb39c443147358166194c75f46a390ba196c39a88390d45219e4338869106d2d9603e8ca290770fc45b247398e7220ea75bc3cb1d6d3b2e742885a9d930f4c2094ec7872e39fa762c373076e0bb2761c0df04013b06114822b07713afe14982c08f131ee43b3c85f0ecd1d4675884048e771cec3a847278e4e1e241484ebd828a085a3d2c85f0f493aee210856e9d273a4c3514eb98cb60aba75bc5770cb61c4275ac2fd05260f5c1dc4eb38aee07ca758ce910f713abe1ec8ead82be07fa755c20103fa0f640b54ea9848e3632753c5770e1d3a960c782169d4717e421a4ea190ae1e0274fc0ed1a293a764398e9b880a1f0639e87c0901b1c9c40685ba9d331c6474bc86f0f3720f43cd479990d21e6274ac13d00513a4e41c8e9190be2172747c3e308123a361068e8b8f6e3a26434876e9d0f21c43bbc8090eed3a1643488669d0702cc1604e81875e0daa73fc3d1082539f642b880c9cf7102473cc86710d21eda73bc0e307b6080273ac3e11ce70f0420480bb0f7e07d4738c73b0ed539be05d81f5024610363b3885f0e95102e20683a1081539b62ba83c103e5168e2c283e3041516862d185630b4139ae1bf83df0815) (ReplayFast.packedGroup 6 0x1e5415850ad8bee08f23cec7770f3942ae2758132a1530a1c42d88610f321e5c39c82d1055609b434e50a781b23b5a3d3c287055d1e563d38794a14b13d409a50a389ea1a2408284d09eaf09647ab50a18e5a1f6a84fc6690cc6175a84ec6c11d4d3f9e1f287168fd30fcc7f345218fd2148283ac3db01ae07ec0ab815d011a3cfc83a509789fa15e42d740d381a6425a84dc3830809426633c8718a12f031c014509581f202c2849c2fd066d424625b908f896642362fa8434a1171d4438750898d9e05c41b75087880a4216758871086af0d5c433cf450e2d1a6e433869aa1071eac3b950818c3e098283dc3db20f541fe1358dfaa0fb096407e82e2a0f715ec8235079873a104a83ac0d703f641d41605077a0e60aea83ac2bb02ba41ce2fb8240a0e30f3c2bb906f8ca61c42836c15f066d41ae27a8136a0d31b0419b4355848e0d52833c53f067941962a98f16a0c701c40144ecf8cf23b3a830c8630f6a166a385ce910e15417e33580db058141760828f4e9d9f3b3c38c504d87fa413282dc3f10e2e4166743820ca0af05440f95055876e0af2829c7b110e141461fa82e8a09f1b6438b504d82022062825c10105d1412630c82608ec31d840e447e98fd221c2823c0d704011d863b38760a08b0fcc1c58e7ea087013411d504187e2083c38b903f82e240f6367836ca07717cc11e5039847a08ec2de800d1df940de3a78774a06b074c7aa50338be640c6021823e9e57121c7954e9580de3a52410c071104107e602381f902da3b04427502f8f5a1e44157502d8f5a216c386502b8f6e1022042c5fd010940a62ca821883f3011c0fc482388fe10d2300c52908fe1ff2042c051086900ae0158601023e1a5c41180848eaf1d5c1185027809e3a8a389c8650e25409630b8640a0470bf41b647578eae0552810c725203f1d0405f4f1983b23c6214ec29d0139407617e83f906d9406e2b48536a03316f411f501787ae3afa80ac0db0969404e0c58146a023062479f500f8be608fa308c6110ef540360e98098a01701a404e50098bfa0902803c3d3082640161da82c0a0073d2438a4489808a122404e50018bfa08fa7ffc06903ae02627fec04304753fee2c984d09ff3164c2994ff780da121c04e477f8b2e085a3abc7570efd3fd6022848d01393fce0af8ff187b23fbe2be81fe9fdb19ac3594feb9e9a12ca410c2df1025109e41084269fd30fec1b64fe78722104a7f2c59d1fc71ebc4004fe185fa0cca7efc6231df93b0e019813903723ebc45a88b71d853f7614d85d69fb715b42684fd98dd61a9c2ff464f8a2e1b6a14ec55f013102b632780ad05393b4e769862c903f207c3f084de9faf15f47e14fd58ece39b27e9c3b104013f4673c87189f9f1bc46f54fcd8b321c8a7e5c1bf0692145c54b46119e3a18427e4c7c708453f1e2bc84b0884f00d42134fc59bca145c6f546358c6a03ca7e1c3d503fd3f061fb82129f7f0fec1094fbd85fe051a6c1c303028d205640a8de08e8f15f40fe46358e8e1ca2319c39506dd16c631a85b10c65206e40d862c9a93360c6c385151a913d662fa84b69d7301140368eb89e5701b43fd4ec58be210d2761c75d00153ae622785bd086939be1fc8ec490d3165c10a48219da621a23f2c7e5104121a62ef862e90bf187422748599e56138a42bc6a90c81215609e880890a315b4266484f818a00a241ec86b10673a4475b48198b22086240bc57b03f920566f382711bb1204e30f8efc90231d5c0054809835206b41fd88078b2e08623fec625089d1fee30b844e885306e421447f9844a3d623fbc3cb1cdd1fd61e68eb881130d1c04447c38afa3b0a118c21d0461108e20a8422884b1054212442b882a10aa12ac21f04a910f620b843c8ef31f0c3bc476d8f861db23a9c7c30ea51ec640487b08f6b2024403478d8f6a1e32395c7b50e551cc63da87308e931ed43a447438f6a1d0a39fc7b50e7d1e7e3fe879e8e5b1ff439647f38ffa1fca3c3c83d0f0d1d3e41e874e8c27215430947d190aa1f423d3c8550f4d1ebe42f87ae8f1f217c3c747d590d21f523d4c8690f51140e41985028f1720cc3c547e7906621423d1c84f0f451cce42787328fc3213c3f047a190b21e8217dc85705f51c9642b87248c27206430945bb902e16ea3edc8150b751f6640985ba8faf20442dd45678ff6159a3eac7f50acd1ec63fc85668f5f1fdc2b345038fce140a24fc7db093d1e8e3eb849e8f431f5424f479f8fb2127a1d5c7b107551e3e3d783aa85f71e7c17d478d8f460bea3c5c7a105f50a463c682908e671e2c148472b8f1e0a4201ec7330079002e395800a8e531ca400547258e4a002a396c72d00151cc6398800a9f7715ec7a04f8180ee3e027bdc1df1ef50dc620f83709ebf08947af4f3388423cca308c0650c213eae1fa8ec8853b08a414e4261844e0982121c225048509061128240847b089411e423f844a08fa227c41f089d0c2611583088a171084285423b844a08ea753c3cf1d4d3bb603a8eec9f0f18847d54edd80f23b72302c3b7076a0daa131c0290b96098a21bc605082e3e1c21b4631830e00a2162c06903ae027a12bc607043e18c412b42bf857e0ec41624fb98dca1c227dbc6890d653e360a481e49ec31b9429b4ee1820a04ca75ac04509251f362b484cc8877181421d8ee11ec11e061fc8eb48ed7)) (q (ReplayFast.packedGroup 6 0x7ca917c2cf07520d72916c63d021b1b2c3844107821a041a915c23302c20ce287bc16321ed48a61c082471a2d489e07683ed2345345e68b90bf1b1d48961238d8ea447217475352218f2e1da290fd199161d48761aa83a9059d486e1238ad6a43313e47f65217885a12d290ad0b50ee1432e1f08ef3050e432c3db52138aee39d2908c15b02c600a2907c3e3233248363c48408a417063c80052099d161022864c3d920da057c101833301be4322903c3e107c62d4a902d111042d480e0768b84a4032f2c8fd8bdca3ff2c3c8f58ad68d0f155434351fd80ea3bf28fdc24706fa37c27eec3b707623f728fccab30306294a8fbc3b707620cd2083c107005147d60ac8028a3e72a64628817716d547c618086bea3df2b5c51f83891b3147b619a8337009a08fa8f5c37d1b3147a65ee837f14e5479e2af8708a3cb1b047538b20a3c70bfc01451e192f20df449751df835a01dc24b51dd859e0d2c1035157879a15dc8ab9198a3b71ee43b39198a3b31b0419d51d782b600a239dc73b0f7d475617291cd05d13f767608fdd0771474e1f183df16d54746024900ea39f01247ae51c387c2470a8e6c07104c9472e3c4840aa39334548e3cbb1181e311485f8ea8a38b34246cf811b1a29470e1ef8c06a383047c68451bf86020ee28dec41d083e124a8ddc0ed041946e60c18206a36f463419d51b5846a0afa89dd13b1e2146ce12391b1994636348d7c06b04bd46b619183b8a3571b1c42287d8a353196c6d251a789ca12d28d2c3df0ea1468e2c4820ca3430f6c07182c0a33f0fec1dc519d852e19428cdc1830b12082a8ccc57721d1465e33882d0a32b10b42ff51939d6e15dc42e90e8a3230e24205518f8bae462c12d836aa31b0edc161518b8dbe1b8c2eb51898d021a142eb4fe985fa3fa28bfc3d903fd41d61eb823505260af214dc29b0ca11a1e21f85388d071a0c34385d69d9f0fbc7674fd9a2e241d2317c6ed1fb100c623c80308c0f181c317511987864462213c469084d3d960078f648ff3013c3fc509987de426286cc50721b1416e2c5905aa0db0f648365057878e415a281c41b0a050bee11182fa8f1b088c3c6478b84461e2a148c22105211cae110872a8e4f0884393473384421cca3d1c4190f451e8620c87a0893f106424f479f88321e7a8bdc58b22fd413e1f5904ea2eb163c8bd515b879e456a8acc57922b140d60349034a08f0f6c8234823809e208a300c0770c0140062cb91748ffb0144800407980f21ff27afc0511ebd46161f88e891d0a46128c3c3f7220946162c5917f04161b3c0b88536a30721948c0c7c11de545fe1f88716a16b0f3c2bb87671d2207cc85a8ea6a09f161c827517d8dbe1b8c88e517b89ce13428bcc3bf080545de2c58e891d0a082c1a48716a2eb0ff4089821aa2e7160c2ce4f599eb212ca8b8c0d7216d45be3ff859ca2db16042ba859c9f7f068c7df516b9d0a1c541a687aca06f083481b8124902302940198810a2d316240bb820aa2cf16142cf884d0ffe19c47448f4f01ce083241dc3eb107545962cb9163820608628b0c59d22bf3c0438b515d831e0fec1b4506385ca0ba40559062a0ab0f5c82a8334a2b715dc0fa515989ce12da8abc76d10ca1c42769ced309a145562be8200a2a70f3c0fa515189d212da769cf5100e6132a2efc3df050e100c1d58341059d0d6e254856e86b30d6c1d283588063177c7698030856f17dc15b823ea29f188c132514d868a095a79cc01d1e713b8e7718710a2971fac388514989ca133215cc0490571451e42286c6a28b065c0f242b98bee0ae411f51438b8e19ba3abc5e9063e1d5a8a0c07506c2097a89fc58b041918be2ed82730c5d44f62bb83cf0e2144ee74584068eb301e43ac51398f72100a015c4770bc209e401551378f2e1ef2408c81102a944d62f68640a267107c2665131883e132a897c395032e44ba352c5ed0c961a94337512f8dca0db286dc04d21b544b6353866ea257192c79a512989e204da24cc41d083e1262893c6c9066d44962c290f484c7089c1315123883e134a890c4c3096d447e1f18406a23b198433385d6a237108420f8534a23315cc84351178452089c17151158aea415a889c4f9085e1272888c19b034200a2887c5830aea1eba86dc33121b5443620e84b0a2170fec2ca81a3042d44261fd818f0425441e2ca8191042944162ca8191042d440e1fd819f042544062ba90e8a1ff15d48748ed90b3943f62ba90e91db2167a87dc76f0b4143e63a9880aa1ef037c10150f5841a0ac63b7859c855b0ac41d182aca1e73a1474483f12172083433880e709a543c62c984d2a1df1b3c876c1711ef143ae27484d0a1d30f2c05d81f4a1cf393467a84591ca516be027908c8b1b16342a885aea1cb19e471c50e38ab207aa870c15f0671437e1df87a6a1bb13ac25950db8bf6090a175c5930896134a173c2eb076a0b9a86cc5930316156429b50b787b242da86bc0b3025d4356367836aa1a706540f450d19cf21c5a867c0d903f943361fa82e4a1971e6416750c98bf608fa863c62304c143162838146a187112c26650c18082027285fc07104bd42f676d84cea17719e485cc3f10b161c6285bc15f03f542d60a49068a1670fd476345278b92149a817c287205d3bbe0738eeea1631eb43c882aaa15f01d412f4795878a0bc41bc822f0642) (q (ReplayFast.packedGroup 6 0x36a46cc87030de22b5c6d18dab00fa177430186b51946210605084510c5a207442086c6a3df47bc1c79280a3b305248ec435982f21b641ac5281a3de048c38187050de20f9493d87b71d0a3a2408b8da125022ee403e91b11946091478d832d046634b47ff81b91a954a065408a9914c63ab4754904f14a63b7412f8ab3034214e28f7d28105fa0f9409183d7078610243dc90b523dd4a06091927d1b3149fe0208332a4fb49f41c4837f175149f654c837d14c549ee2058409078249e651f837f161d49de1e1870ea4eb2d247568bca9dd31a2477452738d9e45ea938c3c1077e2b9a937c3b305fe49b67ad8218a4d719c492952699f163ab2933c55903220792932c7fd067146361eb918d0665498e31f849aa4c3061c7ad525f8cd60afa89bc6c90e110e8e1d182cea1bf44dc86f525d887e125292dc22d066949666f890491c1d41a6076906882470e6c091525381ce43aa923cb9b01da2ce290dc06700de078a8f5c04903f543260d881e68437086c5a4412382461c8a10dcb8523262b22091c21b23d60f640af83e502460bf483683330d8217ec1e1823f081201243dc82031d2215c43874123824647ac10d86890afa13a4864921b07660edc2e591d4a4374324115921aa47710fc26752399db614e290dc15f07b215f410180df21920ecc1db82ff1f62133c76d82eca3d7086c09183c307ca47ac17e840907f21edc3dc8e891d0a1d9c90592450b1640fe8bd903f041548062cb86892401483e042856b097147ae1f2821b02460f0c20487b90ece487c90d91eb241d486e1f283c308121ee43b387b71d0a487c82791e7243548761168338a437491c592520f87862e3c56b920f1671480608990eaa3c708ac8f1421b84361c8a8ffc25b1d9939f61f28e7c9ddf42e4777913ea3cf0644800421b82461a441f282c7043625643c091fea0df3a44837500b90ba456a4adce910ece15dc8ad87110166194c80b472b8ad212da10dc3c30e55048e391812312b60f0c1f284090f721d9c8058ff307ca0f0c20487b71d123ab43dc8767248a0f0c1f284090f6e3a1410d51e180e23bf24adc9590d220f0c4ad8af707ca1caa4adc95b024547762ac836f23771d647cb515d852e0ee2871c3d7046a1b2c19a495b87c20f5c17e83c308121edc3dc8e891d0a42d410d924f12b5086e17e83fb22ba063c1b686cf0c461c5c2bf821b021e3bf2834ce890f3247743d64c498ce21342091c12323860f0c20487b90ece3124805cbcb23323fcc57b4f138b2643aa624cff32386048c1e184090f721d9c3db8e8918924914756c58b237534768b582d09893048c8e183c308121ee43b3921f1d221edc3cc91e51892039c2cb8d1d02923acc5738ad7050e43ac12391969a3b039c19c822d21c63c4c1d983ad066d31268e183c308121ee43b3921f1892466490d90ca98932e3c1be9201217e347239dc73b0249048e0918959189139f642d886518db45dc74d495982be0f5c928412387ae494c09149098c7e479a091cef30f723a443db8e8502460f5c14f91c30d220f0c4ac80ed249e24244858b6b0aee48e47538711051e0b2c2f187150cbe1b4c36b8e7c92b33bcc3dc87670f6e3a241e1895902923acc4add13f1591256677987b91d220f0c3db8e8924761c3c360922b0f7a1e1c19c822d12b244fc5b549599d0a045c4ac8c6d0ab2402a4acce890c7e157c0f2870902e21b3c103921d1671048e1eb812301ce41a44ac895b189242dc75680cb01ba15a410a8631831a18c2624d1c30d220f0c62450698246039c1eb83c31de61ee474891e102be3ab42b4857104321c3c1d99068a3c33bcc3dc87670f6e3a1409180e7078647840a48eb3161e413c8838b24a3c33bcc3dc8e910246039c1eb91e5066e0ecc40350e39de61ef43c387b90ece1edc742904f164a2ef48ad837d048e046413e4123a386048c0af90b70166478460383c308121edc3de8e850e9e413c0908c1b00f6438a8f0c3d71d5a15c485b80dd019602cc0af83c31de61ee43de8e910e9e1c3c09086c100f641b40f0822b05fe06346cc91e10051048e8e186910786048c624caf70e5710242bb83d7053e1ee491c87671d22456c7538711014e178c3954123a3860f0c77987b70f723a143b3812302923acc587904f164a06442ac8ad7243a0df412386cf0a7225e676e8df082473bcc3de87870e9e1ee474887b71d0a0f5c8e18117024647949158337067208ac1d982ff045a496c6368c51189225e45d4858701021c64092867109aa165c92c4c6da09e2ef41238c6ca4b73c4c0c8855903ce492e033809c98db31b45de837d010209f2091cef30f7a1d3c3dc8e910f6e3a141eb91c3078618fc2af91e524560cdc384822b076e0bfc36787150e2e19c42bf85630e22194c92584d51d06048a925d24b24b33d6c26852579796464c57b52558cb60a1c1555203a406307a929c15f24a3038c0fd524f959203b457b524d87ae0ee419982331e7d492e4bc921d125d492611a86cb0671491e8cc8beca48b2d248cc8ac8a4872f2c8cc8af6a43f487c5ee4f5b821e3d6a920c6530e1948fe201923d9d16082a90ec7a90f32091c1be921ca01707ac80581e4a477158c2bb820d159120ae2bb87108e571914395882b0cbd48e63dc87b7216a48de17787aca46b0fb410652339d221c427d8c1111f6148c62bb83cf2446) (ReplayFast.packedGroup 6 0x46623cec79d059d33062779262996b330465a82771989493e27484d10d0a175c88e85f9096147be90f8b6b0eca47261f791c79d123ab28a7cd97194a363c1398db0a0ff3b6c2695037988a2ec460791c723923aa4076825f16e2379e0c6886896cb2d946f3907f19a13dde283853c96cb2d9413982791bb13cbe1368d8e9af708b49594cb780ce01ac1714c658d1a099417142b587ae0c8c15a4b65996e09b465f495b87ae08cc94e451b802a009c0b343658b160fc417e836b1af61b3c0b88f7686bf2ca433c8af685bb2d941af83f523de0fe462283fd16e20b74550895b06a90b761cd8b6506be0fd48f783f9188a0ff45b883b3022e2ec416e8aa100fa05d41c08d4d24fe329216ec35f23de2d941fa836507fa1c8c83a83f91db60b745b8858b188a261c4c583dd076a146c95f87651d12082c0b8818318c24af494986232555146e8f78b6506be0fd41b283fd1cee1c8c58b8b710b160fe462283dd0cd6405c059915b0eca3a241058171030631842ac8edb03ce4a4c035914e86cb47bc5b2835f07ea2ec41fe8b7107ba0ecc1eb81170e460d9407382e1227e1dc43b392bf066608cc9278067013a18fc90c43658d120b9a1afcb650a3631941b2835f25860ffa1b2cc65048a47bc28d8c0f16ca0f7408b8bb10eb24b145b883ff01da162c75683650eea3cbc3cd8aa105ae01f4338903709aa133c03881150996003c2c9809918c205dc64752c587f64b0e85f825f00ea21a2797cc6523de146c6078b6507ba2dc41ff80ed1d5a0d943b887750ece1d3c95f8f2f03c10e8e1d1870ea5833d6c43452bf8292057c58b9283879e3aca927c33703d6157c37e8c591b2e4a0a797cb65076647bc1eb807b024202cc85b90b5162d344e22084ce98cb47bc28d8c0f18ca493c5d84c65a3de146c5b283d7181e045c5d88ea91b323634622826f07f6328c5b880ed1942345463280670cd602ba28dc39916ca0fcc79783f704be46bc03a8d130a36057c0f04f2f8e3e3cba95ec5050dba4aee36491f0a557427c954c6510bad1ca639987289e5f2d941fb83f325524ab46cc8d8d068e09c46d586ed1b452d965b292bd0d122d948f78f2f25562dc41f8858b05264aec17452bd9e5e1c8a95dc0e7041a256e3b8895b1cee2c5a7bac3f10b163dd485c52ab9dbe2d92949c5590a71491e22b8ce89e5f0e64797501187e24a4a4adc3cf12b53cbe7d58b649af70bf41b44b65a3de40441cc8b65202235ec1c7929696cb303c5d88b7101da0f5c08b91c91a2a0bf41c683b915423cbc5b24d7ba3de35ec6079011248e493e1c78ea91889491e8f78d7b1761480e1238cbe856b0ad41dc50c78b2e38f610b806f043135ee1cc90109ad30f5c0b180dd03f5348e04c8c7d008207ea68fc85b1d0a413a681cd8d1a2a0b346d34c7d807e026208fcc7d1a06047c68f4d1b8ad2134a689c24504c2431c12f90bf0c3201d46898b9b180e2a045a9807d070205d46494d139a26348c0768b6b2576294a28dc759048a098484090c704be42fc30c80750a364a949554d139752491c6898d1b1a2d146e38f8d7b25520f9c69180ed249e480c87892bd0cf22e047428d691c7a146c38c4c7998fa31e408d8ccc9a4731f468b827b1a454af62bb83cf07ae1d9442d8eb322b64794388814901660cdc32983b7058102be0578f51058135ee38f8d7aa57701f41c08cc6a5730bbc3c750038682400a926c43f1e8946c612383811be140468f7924d07ae104c607898b022e2ec46cc91b105fa0ee4808836d0c463bf403891031a2a03b45b850119b3246c417e80751dfa18646d1827704f635f46518233202249fa8d8c24504c246c430c827b1b4549361eb8413249a303a95bc03f013549361eb84131316045c5d88ea91b323634622826f05fa0da4651806924fe06249264f458b26132a1accaa1022e4a1c630904f1e8a0d628f0c62323c14ad6435904e9a370d2468d52af80ce4abc04c52b382920cca958c067013a4abe0078114a55b35ec60352ab980e306c5a992958b120fc482781831ee935ee62a8b6b19430fb494a4c9f993e09d41378d7a993f32841348c9e9b2f365c138826f195d365e6cb827b19414aa65cd8bc117522ce41f392948ec30f3c3b08eb2a54f0c941dc500387ce0d1c1649002a54b1564940527f87ae01a493f8098a54705240f352618b2e085c9308218a4ff08cc93f52a1848e0e04660529f8ab207a294ec03f05751c6e367871aa49b0f5c1dc924d02c23cfa949c29305c63b340738671252644fa94dc06b1fbd4a660358264a52f097c85f807504253a1e7439098a52b19e475692939d0e42e28f7c40123dd4a462c390989dd30a4c77450758cd241d2774c3fd1dd149ee07182ba935b1b94485c1a306d9206e840927a86ab162c78842d188a21a448278247050209f410e85e105a20d54485928713590d56948871506aa19f417c881aa5231b4c36b881b901a206a168c28f0cf60b42554c11715022a647568247209e294c559928701422aa4040928ca51f420476e90bf21e14a363829281197d4a2e07192898afa12da943c5950c7e1554277843f0936124c022809900d2043c942c8510a694a0e0408ca4a503431c76e825f00ea14e28f7ce7723dd49ee76e90bf099d49ae93590b8a3df1c8c8f7811702461e0434883e506160f0c93d87b91d22256c8f28a3f24f2)))) (q (q (ReplayFast.packedGroup 6 0x2e3a669c2dd03de0dd408f8723155231e4903840b243a1edc3dc83bf24ea471c3b3828723de41a49224c79981e2f8c6228b7107de0a1c1e68eac9553048c81b411f873207ba08ccc79023e046408e8d10925f475c70047a9a1be10e21acc57d07b243da168cc1705ba07bc10291e9050e0fbc1ba83cd05a22ec44978ba9125a100c3db8e8506be165c274904f0ce22ef435984cb257a112488e42d1982e31340f782dd07de08148f483cd155201f4143811706ea0d6420187b70f7a3a143cc87a90f0e0b44050920319a61eb412f834f00ea32421acc24706ea045c96183590142480a554c3751542100c3db8e891d0a2aa28f4c3ef06ea045c5f18a7317ba2e3c1e1840300fa091c3db87bd1d0a1e643d48787209e0b445f680a12519475e1a787aca3630e6c0f751338a0e15ba86ad1e917c538f62cb8ebb24d910e61df840886d309141b441cd8ee61d8c0e6421187b215f47f987c31eca475c8bf41ef83de10e4108872307ee0f642094b85844a08ac19a49ad80ee1332108c439182e4b3438f83cd03de08441fd82fd07b2165c10b821903322e148f58335044a15f42748f5b221a1a9c898479d87f626b2108c439182e4b3438f81ef07b20b741088597042e38f43ce8ff3035a04f47f7479d87de0f3414383d903362e143ce8ef30f7215f410080b324412e163608b851de61ee4748870f0ae245fc4cf89a302c649a25c2c3d91316261c3e192688f3b262c4c38b84842310e4966871f079a07bc1ec83b30b2e435486d879d1fe6084419b833523d6056c1128f5b042a490c88dc4e909991e7643292370f82086c62242118d82165c86d91330e1e08442b8917f133e058c3ce50d583de10e42ca90db07660f6416e90d5066a08945c250db8afa3aea86ac4390b2a305c966871f079a07bc16e81170dd61be437b91b121aa043c10885390a6e446c21f856b0a0e45fc0b190db24d2026c6c4892ca1ab165486a918322671b0436491330e1d48de42d88651d0a1f04827821b18c144ce2b88ebb133e48da86ac98b130e44cc5c2d2bd0b2a13a45c286a7259d2e1627485950afa454425880df019a4444932879d82b63d6c10a443985ba49bc39190d5182e10e41f98439050e0fbc3ce8b7c88734ab41f783cd050e3ab45c2865b0cf20d7c21c885b05aa1c443cd856310de4262756c0ed1d5a416c3b887750f1e1e6c93cc34d059d49be16e871f24de048c903921d24ea0efc20487b71d123ab45be5275a40e0efc20487b71d0a3a245a98a8122d244fc85c8c1b24e3039c3388f12a38f481c1df84090f6e3a14744811724e20a1c8e38b6b0afa413c1af8201170219c427485931da549c65a98a8106aa301a937c71f18b91e76076879ca07f162c1f8903e9f973f2c6d0503f9d123a1481f45fb866617ec19b525b85fa0fec1b552578b2e49ba8f5c3d902c647ac19c524f87022ec2921c077035948de27484d10d02493a8cfc2fd233d48863c992370f1d48765f183c304363a2c93a51b19fe607ba86ad2c517953a86152878e9a3b0cd42fb91ec998b1ff425a4c5581da416a485ce8522f50abe91082ae83df33140f78b1702462bdc1f082dd15ce0f34143821b0f6e3a2474287991d5a2b242cb890b05fa442c1fd8b250432161c073871721aa0b3a485cb1724f23662403d2d90e2110e632d8791106e4b721afc3ef0f3234720f7c57703de0d7c73a92cc86bf0b741e0924304a31d9c3dc821b87ca10220f7c35f05ba0c2c10d8c0f17c60f3c05d8287233207bc750890b075a10e407380ed100e2dc2127c251049e428260fc06f034d07be1e587650f2207bc90e82a892170f2c19a8337045a052492b421b983e0f441af82dd0e3e315417e8335066e08b40a483f3079e086c75987650ed23a143cb890b01762fc614382a892172fc41f7867925221c544858bec98ab307c38f83d106be31548d8523785de496c1544c55850e02ec1e591990eca1da43cb82a90fea08b462a833523930f9c91b51b185ba472460f871f04360fdc5ee8a73252e46c45c75257a57e07ba90ec1492439242e367890a983f0b7438f8c1ea3cb0e040e4c07d039147261af82dd198a303c5f183cd233202ec14387650ed21e5c154822d067205847508335075a46643b28987131647249308b709d630fb47564ea185de0bf43d683e71889331616e871f183e39fc6624c1fa4ae307a1afd2d706be0b7458b927115ee0f8458b84090f723a448f249899d6210222efcf51001a3d7221cc3ef050e1d943b487671ce21e643d6874f0f2e1ee416a82cf0446048415782a90cfa19ec02c826b0bca00bc118877b1d4210e417c85df1312203296bc35f0d820b7491192dea267165c274913325ad4b7e5f18bcb07820f8420492db9d623a9a934cf5b25ad2ca61fb821886bf49a436082dd0e3e4b6c573835f16520f3414383ef0cb61c3442d88610f321e5c39c82d525bb1fd408d869ea5b74b343609222a5b3158c38c52d78b2e43ac96ac6cb0d924622969c759099d4b462cb90ea9cff0fdc73f52cfa23a112426552cd85ba2fa2934c6c105ba49a2965c5971d494b260738806a1ab091486a52c79ce221c2662c2dd04374b141f7821b198a328459452c5969232845f8479d86ca3ab4122879ca447488c8cc52bfa4420aa2959c3f71d8d49fe13b8dfa8e271db4389526995ee488c9214cc5a4d2) (ReplayFast.packedGroup 6 0x162c981886b21314cae5e08387156d4bce1e787671d22456c41580b325e5355e33c8d56a2c7165c1fb9162a653217475b53279d961c428edc57723b63ada992c2f1260947e60c9825906dd47ce7b6904303f5344668891f29e734bd479c85d684cf01d413342439ebe090c2fb84b0983f4c7c60f4d119a2247e28f2d1e517522e8c1bb8bb0a64703740ae81faa643010c04c531f803e006408a4f399e72008c08a531d898e130c24945f98bf21b3298dc22f17614c6612f91af00ea078298bc13d04251c562be815d0e293a7674e904e9d2f3a5c1695083832a019c0f4420fa106083a902c59524094c5601f81e0a4a30f6c928531382a22c82912c3792449493e1fc924ea05b0f14150831b061a40b2988c22f1af94c3e3db84388f07013415d471581be07f2305c60b0c1e1c5212ac21f0f060952986d3070d994c2e1e18710a61314142b753078dba14142994de78dba1b8484f46bb9eb6379c01446218c421aea982c287078a1e3a8d0c66b23411c3638692dd8f261e3c18982aa9da33b4432592dca6070a1c1e687930f1e0c3492a5301870a472c82b52ff870a34ba97ece8b08054bee9108770a5f335fc90fd21f1d654bde21984b4a5eb008400d811486d30ea41778369059d4bce32982bea5e3415c1f382f10ed51af639a87b886131af4283830885af0fd41e982d6a3df0fc48f752ef860a0daa976c56909a1334e1f28cd2a5d7142435f52e98dde1be435f52e7a5be1c62972ce891d0a3bba96fc3cf25bd4b8e1c28fb320ad4b862748feca5bf21ac4398e9ba4423a6a83cc3f720f14b762de868ea5b3033c88852d782f23d1a967c30306d94b3642d8765078e3acc18a8ea6a58b0a943d652c3808e05b295fc02100260392956c03f03cd4a5e7429098a51b0eb410c528586220aa2747cef31d1e1ee42b19232a4430f3c9104f4787d61b647a3904ea4fb05340a98730a4eb0f8c204526f857649b62fb9262a4d30af402492658be60902931c0430481493e7448e85207e0edc77742d785261cd443587711ddd0b4e16b83a705a54776372819723b9491634a8710a46f194c25a52218ece3a44759831d1d4d473630c91cca43f0c7c7535207a40e466239ac3cf0aee1d9c74887349ddf0fc4777519b87d2466a39ad15b0e6a1c428c2d1850ec948763b381f2a013014480451e5a3ca30941c18c44a3cb0de41be8c2ea3b7218c73890568e2715dc1e7871322b53cbe7978db09a333724656811d1a31475e08e8ca29217242c3db51d3854e36928d8c3bf055545e62cb8ebaa27f0cdc0268334a1ab008c00a80e4a06f162c1f8820a8ee70fc48bb412387e244fa016c02d1dbe048a1b2c55f09390b7655480430665048e3b9838f02464354016877307f20bf416e91b116fa00b417e83f905ba45e41e683d9005a0fe417e811706ca40fc12c87b71a46086c81b8ca2a36346c45a48b71248a0f3412851b1a2f240fc1e687650f6e466410d8b16a2f32f8c836c3c307c6262e2048987a07e1eda091d0d50ee6048c5b88123130e262c01683f905fa45e458b83d920da3e24420517982460b745f1802d07f20bf48cc903f0ec9435682287738ee648743914773a43a46c41ba802d05ba1dcc5ee8b6b188a048c8e9917915321edc74491690d1231442c99253227d1dce8d8921d23b6487c86a8b7d06ea0fa43b991790f6e3a248eb477395422ec40ba83550ee61d8c8f281491fe1435616e90d4a43f0e6c8d851dba43a46c41ba82dd23b62f74622921f23a6481e3c49178a3b746c490e839b005a0b7486a83cd23b62dc41289244a3b7476c1f4920702ea3c44103857f01ce471a8edc3cd154228fc8ed821aa1ab43545a4521d873246c2909cead1945481e3b88e890ece1edc8cc8a3f162e0dfc8bc50d587d22f8c86a8a73078647be2038e8b06a946c68f791b11b32480e93e8c45249e2a828f7c02d23d30f4479d51d786aa2aba83fc4e524990bb683f82eca3633fcc16e91d702462f8c6228b71162e0fa48d851d79d8e00b416e83dd07ea048c5f18c4516e22c5c8d8c58b017646643b287691d121d3c89f820b01ce05c40c18c610ab207a40f281612361471e34490eaa36301ec08b812709aa416421f806d013943de2728595087e437e08984cca17b0a6406680b088070f7c20150698d9e242282cc593250934460bc81751701342e33880e705cd341e85e82e69a0b058c11c833899a73a7438c4c79853202c2172c229044e0b9263bcf630e19319685c83f10b164162554c3330bf608fa424c55f24c5210617e86cb0d92463a40ed03f10b51df6345868d0bad181e0f78f5c869f3a141a785e18ce242e21a7c3e91d123a1489f82d101ce1eb414282e88657067c0cc80288653047c03a82e285a30fac2c5917b069e082a0f7c04700920ce208fcc6505d100b60f7838f0059016e6838d0d18ee09cc6838d0d18ee34146858d0f005e178411884770efa2074303402d822e07bc08f83d10e461a44554832b06520c9c1858d7d1a5a36a42f482d11a121c1437887031b4236ac6d186030d6a1b1c420884919461cfc02d847904f200b2168c11705ba047c1e88aa90e460f647568ca305a234446698c79242649d2420cda30bba0c2c4204cd3947e01f456b411f99a6047c168c1ef0e4646c4378870305a140de550807d17613ab663e803f002e0392688ca7300fa)) (q (ReplayFast.packedGroup 6 0x181e015805b0d4e1aac94545df9e0a247a08ac2251a39016e21b802b0d121aac35486a70d220c2c38f8611022a15cc2ef860723822ccc6c4882113d2016c8a6d1d31af904569ac8ff31eca045402a806f00e2453c3fe8a5f1afa36646d18da51b1a352c22885e52299184621b802b098e1aac35486a70616042408793710ae6181c5998821229e35f46cf8da3194636946c68d9d0bca00bc11884770c21181e38f8681098e1a2435586a90d4e126c24b842d0dde1be420e8607096e15ac8f891891e6a4dde8a79348a6e34dc41ac93590936107437c935ca6eb157c24d5373892e107421685d6886f00ac26386ab0d521a9c3788705104236846cf8da3194636946d58d9d04e611dc2ed8513086d4dc61ec857d06b24d6488684350b8a473a4e0c545138100c61138030a6df0eb48f642739946368c1398d8ca6db1104313534b88e2392a196c0e100a212d2015c4e900564d2c1968fed07360f5c35886f70d5a1c04915905503d207ac112806f02b202bc7d8841f26cf3d34886432da69600ac27481091fda165c1cd86b10dee1ab43809131065a41529a5c4e900564d9c7f651cfa42207fa7aec5830b3d0cb611282330c620cb26d4c3c103e901ce0398e4f08b2396268ec22905792e260398ce305b7115c675407388ca11c4723402b89d200ac1cd871f00e6039c5c486530d5a36a47f9857305b614fc37c86072382347216dcff3073607ac0f48161211a3d747f591c11f0e1c2419882da84370f0c10d4da98736165c089810f2262132c7528edd1b512e261cd86b3166618ec37b90e10672181c0b0934a966702149ac91cf0969189604284b48063107c3128079257a175a015c4e926ce00c438f802b00e6297e6cf8ca31b46366423b827b16662eac52f8b890b060fc41df81c70ae63c2a9b3c03100e613a438090f59b3e328c6d08d9908ea071c55240318e3e01cc274869106ea0e3c37886fb0e061c1401886b2811315144df40318ca6367c6518da31b4211dc01890f5095a4702015c07309d2165c089810f2262132c01580890d66194c3ac8da9a29e367c6518da308ee24844f9821126cd022637686f70ff61d642868dab1b52366465180891b1900ae27485970996044c03986910de21bec38187050eb21acc6d08031010a12b401549c18a822702018cca31b4e36ac6d48da31b36182401852a98c6e18ec37b86ad23da08ac1db92a8a027141c809536b877e086a9b4c08506714d9e26c8ad122ae2e227efd0bf1fbe408a9b2c123157117be2f785f306694d8e3568ec50961219e2b9848286bb0fac433835ca6c3160c1f28f0aa6bf086c73c8fe6a6b715cc8b051b7953a150c62d516187ca262268ec5830b3a1ffc4008e891d22048c4ed89e3077e1c42039c4ef0c7e3fb403949298b060f94241c3c31e15014602891b680e701cc277863f092e330438287fd0d6612b424145f58b064582213c92911da4a5448d407389de01cc2af863f0736127435985f5084e4864256823f0907470416dcd8913e90ade6f28df904d6333a039c0730882107c277863f0d66109c16d849d0e0a1bbc37c84831a3a0eb41eb82b71eba00ac19c8edb1e2a0db2241c22b0905347668e8335066e438c331822502ce4bac2eb42db89de18fc3598441098a107c2fa84a924321984256823f0056089c3ac8edb05b63ec488e862105fa0e3c42092ea884f110420f84ef0026109c23f87050dde1be40f784b3223a15ac8f8448386024472213c63f222501ce039841f09de1a441ac935b08fe120c38286ef0df24d74055810b0eb2109a9aec3d923c60cdc19a822524214d6e1ec84ef0c7e1acc24e84a9095a08029acc57d09614d5e4f589f107de44629aac3c3223d4d4e0b882b0a6a3161439e8208a68f194c35950f594324d1c50e4b2b81aa00a23d4c7a9074a2cac99a83ed17252cae5958b3121ea2cb23d4d12516562cc43d48b2ca69f17dc818501385fe404a99ec9d913e2271c1e08f6aa3eb372c2328caa8057367c6be8da31b1a369c684802b1945475e007800d022946b64f88ef313d500ae02c802a9bb74cf47158df91c46333c23b8dda9c0b07ac0f48159036137be6e78d9504e236ba6efce511cc211946794ddb84e62cca68ac04123ea027a3b7c76f041532f668a91d71b3d0ac62c282b10415109e8a7842699730f8c7464327864e46b265ac5810b390cb60f1832d03d109e63fe9321093909b665e8ddb197209b413c8cb49bb732f413d8271196932e665c82731bb532f665e8ddf04d209d465a4ddf9c0a09ac66e4cbd9bde377c1378cbca69b05840ac8f5aa36f0f5c025804f236d109e6d58d8d1b3e366c6848da30c1e109a7e5cdab1a963f2c6cc534b886a12d29a4c91110f2245448e8e75118547066cf91c119454d1617f9344a68f0f7c88c534582b2051a9a1c2691af94d0633584e925154cfe037806703cd26261e1898924ed4cf6892933507da0fa4600515581b2455299dc58507c64ce62cf876f041943d61f083bf050e43d421c533787da449287ac7ad0f6d2e9e5d38baf166216241f490f4a66b16141f190f493df0e241bf89ee9a774ccc66781c11a754cce7068cc7038634e239dc73b08153bbe7428e8905260fe477753318206441a3d3c019001a05b23c8c7910f4d4a5e1fd91648f234a5c3c8532f814634b2996c7fd215a3db425a530387e2) (q (ReplayFast.packedGroup 6 0x1be438285b100ee47ac2748f651ff6133c2b0841f08864d7203bc0570e3e014437787050df201dc29f802b09d2133c9768fdb0d6632f48f88ffb08fe01e48a78573267911fe335841f088211fc88e92bf0965207e1f19168901301d47aa45b180a21c1438f80770a7e015c015855f0ab213a426792ed00f23abc8a78573197a4cf2198d0b522b60edc741432d87c63c82192cb2d1de62cc2191c079099d08d6076923480ef1c04028c05100560c8c35486ab0d121a1403b81e9197a47f48a789f480ef014403b83230d521a9c355802b197a368411a8331011108d61eb81150d12107c3ac92d5229e41544048235257a4622191c4e900ee00ac7f683d70d621ab41928fdb022a107c30b863b0dda1bdc5994051873600ac2d886ab197a014442883310de236847fc832c80a30e6c38f802b0b621aac65e882b005616c43558057197a01dc1eb86a7022a1a24381841f087e110c24e86fb071e1bc4028875907fe36844048f1b046a0c8c8c491bf25d63cfa2d8c70325c201da192c6b106490cc6277849b064b1aa426742798b2614d203bc4e90e3e01dc35389bd04f20c940f4802b0d2232f419885b1110e207c3e68f2d096202146c48bb6903f107c7c392d50e110cc613c832503d6057c02b80770d021a244de81e90936126424e843f088638142168573103e1c24364833125aa3cd41369348903f0d9c9bb918a80ef00ac26789bd04f20c940f581e900ae1a4403b8f870e1216c41988d891e262eda03bc1e9099e01dc20f8fdb1a2610fc70286b3197a2704112881e938344748be92ba937b00ac35484cf0c2e09e419281e900ee18fc42a49b58ada134a3fcc077089d1dbe3b7859e84f30c9401587f90d521aac65e8279105702246d04279997a1a44660843f088609e42d8481f9b1221e213cc2791b1220223fcc4e90ff116c66568dc91b9e11dc2d847f98ff20c9487a47f98ff200ac26780570e3e0c9434884510c7e10fc2d891b721d615fc1e186b3197a194c4f289d510560fc442d88631cfa3a247428e71041608347f3915b1d66145c02e80a51d8520264fb8543136916c668c8cad1b5e37246e7827b103e16c23fcc02b099e107c7ed832507b21fe44de8ffb00f2453c5db8d19101126f637686f723e24aa23fcd2ed07b208048bf84cf083e18fc24e84430ff236247b28925239d21567fd844e9013373c6568dc9229e11dc4f9432d938226f42a18a24864b13a419240898112288a192c703071e00ac1928689210232f413989f4864b1c7c381838f06ea00ac2678edb1a0e32f4359865304e64d5a12bceed0a65015e192832d04ae015c35585970056166438284cd07ae1a9c08a841f25aa415442a82351012462495e8560864b0cb412b86ab0d4e015c2cb802b0e0a1be4377855f099a4154119823507ae045420f844310aa462419292eb02ce00a479f80cb058121561eb811520aa0cdc11a885490130754434432d8056095c3558597099a095c354832d0056015c40483d70d4e04542cb841f25aa27ba196c02b04ae1aac2cb84cd0df600ac02b825710120f5c35381150d56165c20f832d043221a41da807705824b6442f480987ae1a9c08a86810d561aa42cb8cc1093a10fc221849925aa0144404870920aa08d48c4862106020cdc25582c1076a4c5c79f480987ae1a9c08a92d50de20e6c028842d231221a492b92eb1011347618092e8976f2ecc2a08bb68bff1b2c2ff4b33a3e22b422ffc2350bfd2b462eb829725552aa62c18f0c93e30f0478642db99c60b6c67d40578b2e00ac02b86af0d4e13424f7c7091f0e08522efc3cb03e504768af859e80af13a438f80570b2e00ac2cc811d13e215cc4f786b31f6e19c4342891f229e4d242ef92d515a22aa42ac84cd10be0064006807725812aa62cb8561155221a2568d14f0ae6165c38484cd1f0e084c1d983ad07ba248c3fe84b5016627d419b81490b061c64426886b09b21d9c0f88ad093df165c94689ee955314a426649f180ae00ac2cb83d913de1acc3428fb7123e453c38f867104320f742c1871910e61f0465e91ac93df18ec37b86a923da448c18092a8823b1c7c02b8597005618fc3598fb70d0a247c8a7811d0ae64d24554855f043232f46cc83fb136a27bc4f84aa98c7e165c24e84990ffa4b5410c892387660eb419a411d8c7e015c2cb802b07b2047437c855f0aaa086443491eb07660fec554833502b61ff48ef491fa102440c77e48558602462208ec63f1f6e1acc24d8759229e0474308c15f03d5047631f849907b2249496a811c86773b747df807880af00ac2cb8b291dbe0dd412b86710d521aac37d838f0de21c141cd9081197a368c651827300ae368423c89f284af00ac968411d8b2e08641d988690936127494384430ffa215419d405788a2127494387fd16ca18447118ccf1c5a38ac7188d211bf238bc08e80570bc6095c36c89f68c2346dc20583e50c0f160c7e844378282059a02dd0b90e3227741f389e0805700ac353805b07ae04543408685098e1a2435586a9086e181c308931f23ae02bc00e806f25aa415411a8f3906020cdc0b3937503d20214974887b8ad612c2308c43700561aa402d8821229e1a9c3408685098e1aac308887b13ea13648fa8ee490f7453c5d9461187ae045424d84970dde1be420e805126e6495c9758f5a8bbf21ec49184d90bbd) (ReplayFast.packedGroup 6 0x135420e841f0926461444584dd0c7e26aa8c2c4d5083a107c24985d10b9618fc9268593229204143474d2189aa1074690517f90ba44f28b5c41d221a12cc32980b32017402c89e5167883e107423a84631c89451e27c91bc9c6338c428e8d64a26f192c32682e8a2630f3432d85730e21445688a8dcf1b9211746e04dc78a2e371a6acc5150a26356288ad1151b9611846df511588e6116c6e150f59b4609dc6cc50f39c4a09dc7054751879e1d4489e50d18d2a3e42806c1df013d021e034900c80bf017c04350c98c7e46f25cacbb50cf22e52414c8290d6a451a42bc6e10a6510f61ea81fa80c7018c28e843c8c2b185442b50a5a2e61cdc201506b8cf22132831c4dd01da404a820c3e30b0a3c32813c3cd0cb611fa809c5850ae64ce27efc58508fd3f461e987349f3f01a40208f9e9f97036425a4fc980ce026a6c7cd7f1b1e09ac6524fb390d63e1e748913c9e9348347364f358ece3cb63dc821a9e430f942c390d104353c0e06490949e031d9c9414eed8b0a167c780917a9dc708bc1c38de09d871e9c8604eb3a6563102741cfc90a9504762c1811c9c5f01ac77e4a65976a299403f89f89c5b0fdc9024e0587e60e4c2094df782ea0fa41584ddb900234863b38e9122b644f405992369a3b4a0c7c5820a9a330bc496b4c798b060f0c1f2859f0ffe20044058e851d221f047f3870f080e1b3c36083750e1130061e1865b210a10e25dbc22f1b092eae78085a0974f0a1c7a4909897270f1c0f949bd80e23be242ac855099d08f61f785f4806308ec11e800d0b7a0992015c02b006203644de4b8587d246e2599c3c722292cc60858c7888770c1c975429b8d160a6a032c0650875297e1f89166944b162c820482385ca418a330c3eb22d516c62c590f288531054214447f8ae63b8a018c031005613d4264416798ae151454e4031805613d41928030815b0fac6004057878211fa018c02b09ea015c38f813700620dd409a810510460e3c38190bf015a0ae478d85b10a7e059c256849c82cf194c88c8166815b00c401584f50e3e04d4082838f217e0ffc38180e7026e02cc3598671015a19841938f1a904700c43828da08f5328bc2a18ad4806300ac27a80310993036c09b4325820604d2018c0310d121aa402b802b09ea1c7c09a8103098e1324410914f0ae60c9429f849b13ed19862c185b10e3221ac43887670eee456c9b245b187ca0fbc5c941ef8b063c0c2ce41679756151452e4031805613d409b80d90e3e00ac27a813501fe041408180e7026e02cc41185b100ae059c32986ad0cc2199c256849d0ae600c48a789f70f51059e20f86b30c761bdc31b863f03de113c11f92bd23ee0ce432885d7004a059a4fbca610a8a2eca411c02b09ea04dc26781050206039c38f85b1198227dc35684cb0b26194c05982b91b122edc41149f78b6200ac27a8137099e03fc082810300ae1acc31d86ed0dee3be40f7823f12460ce477a8eeb1e8a3f2a4f7cce308d233ea4e2c335204e0cca4e0c3cd0e1d16c638f85b10d5a00ac4e08105020614fc27a865301ce04dc05982b91b12208e2b987a88b6300ac27a87010d6513161e581f480af0e6c02b40d5832e3e5a02bc02b0b62184427a80570d522704263849b099203e407f81030d0a1a24410914f0e3e15cc1928bb7124a477403b882301aa02cc01484c50842461447743258b0616743ff880b21e61f041924823805616c402b86a9138220848a7857302061c7c27a84c7093603e407f80e70d021a1434486a710464af403b8925096a10742eb8433005126f6835802a90571d9c6d446aba58e39b2310c3ad06d916c638289c100ae208426484c700561aa427a914f0e3e040c2c180e70a7e04dc05980d90ae616743ff88011d1243cc3b393651b522cc2262c01d1dfa453c8ad88c483ab0f0c7b540578056075402b4499a09e2d8a213d14b0b39075627a80db1fda19ac25a82bf0c7e021202bc39b005613d40ea86ad0c7e18dc31d86ed0dee109c081810501fe3bf402b86ab0931015e31b802b020a03fc77e863b0c7e1ab427a8593257a44c495483b10ca2175c0098435044a366464f80571241126631f870107361fec2d88f4d26c5109e97681310962035421a41d587361c7c01584f50d66194c4e080e70206041407f80f903aa04dc0f580b3095a03542b98159093a098c8a787a9084e47745db442780560414329871f09ea109c2c992bd2262132c224911d1222247448a83cd23061c42213c02b0206039c33386610ca60e6c38f84f50b0626f45db849b0932127422084c50952109c31091372239075607f81050206039c329839b0df204dc05982b90ae620ac19c8923229e07547ef49c1a14a00aa300c601131d26f62ce8ba710020f0c919482b8a7e1ea2411cbb71bb51aae17e936f1de918062a0899c8b6300440b090c888ff3ecc0fa407782b2404a02dcccd04d637da02bcca31b3e11ac6cd40518ae61672015c05100ae00ac03b86a70d521aac23f805b07b21c7c37c8705170a15f49ac928b221a45fc2d888232312214468e45b1885a297a23fcff300b701dc35386ab0d1219c4028853f00ae00ac65e85830e0a1bbc2b9859d0ffe2004742805b08fe42e44e2447f85fa1d9c8ad90b501660eb425b84b506da3bd430087cc80b7160c2ce87ff1d0a016a221c0ed266d01de028802b0b32))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0e2b983c32081375601a88ea919b00d446648e18aea238243ac03510e936c601a88c09107220c44784d9132d220e26e84d71105352620f841d1a92439c22b8d8188ca33826a4c41f083a39148f58e529a671cdc2034d0d87f6063c8114cb5883e10842ac85951b61327e1178de098f303642594995883a15f406c90dc92e3194c25c496da27a3b2c85c496b89d604da4b1c57d01b2080a46bc3d111ad25862be90ce88b3116465749438abe035249cc3c32115249e04b81ea92071e240f948d785fa0e2c19b461187de07ba06ac0d5130616a44d187cb0c220e742e180150616223412085d50d9a239c2c188d71272240c4938d7f045e39dc4a149398c2215cc1e4870f1a1a218c75d87b50b2622ca481c5c3002a0c2c12081b300e6107c20e831b0d8a3604493890306f225dc741818f1a91239e6ea8daf0636361a46bc3f10b0615cc46b88b30ffe3a24742820b22f6145c4ce48d787e2160c20f88d71d123a14105917b02e21b3c29c48d78ae61ffc8c2859e911b01cc4c7461180e6184471880730c223fcc4b1461181aa00d444691a7006a0e7430888d7006a23ac20f841d09ca125404b887509ba367a46bd1a711ab17442e1841d09ca2352308c5a912da184447348d59c8e4d62468cc9f1b1d22365c489611d5e235a06ac88d078616a420e88d512da15cc01a80d511a225ac2c088b310023a443888653132a25c432d89390afa038c25c499591aa01cc4b185a912da15cc20f841d0c7e124c26a8c7891ab235449389198706102a46ac5a913461efc3da80d50ae622cc2c0899c916701cc46a841f083a16742cf84d511661252446c035111a2382459c601083e107426a8d33116522361cd861126b61b0400a90e10b86256411f4611861616a403989950c22223247bc7c1043523564c986011969035646a841f01aa25da46ac8d50b52268a308c0970c21235646a88f706ee0df448c48f78b060f0c79448d58b0615cc1e18401006a16a4039841f08420e6c46a92770d8223dc20187b71d123a147f386cf1ede14e438481710e46168c31f88fc91ef15cc1e1803511aa49dc360837d0736170c00a88c502be4384928823e91ab216c43287c1235a23541ef8e85083e10842c191771fce1b3c2998f6f0ad23abc46048d59d0a3a2420f80d5073623540af85831fce499c36788f70a7205c42d14f2988061edc7428fe70d9e392a78cc5831fcd2e262be8b888b5315e42d44e51a17221da723ce770cdd38c601a88d892bb243c076895c9b8338c470f4db987ee40a26d8c1910a692e2601a88d6906b0ed420946b187ea3ca2306c015003a0272039c0731712116c3588db1240a18323a4c8350e9203ca6d8c0731712118435884510b96170c20e91d31b752e2620e86b1083e36d2358c07308aa11b4233841f240a370a306c41f083a183472484731c891836230845b1c990b6e2b481fe80e7107c6e0841d00e638ac22b8e1a80e7107416d84510b86172c039864085b7388c2298e1a80e7005400e807309ea0272031c60d00c501ce20e841f05b601cc22885cb0b86190420f841d1b620b6c358807380e6118c23c846f1c910b6e6d88b890d620b6c20f841d1c8e11542308ce49b63459c6d842db883e107416d4ce392463bd25c4cce3083a107c5c48cfb08a2170c2e5864099c7170c2e58451083e338c22a8db899c7107420f84510b96170c66f8ce308c219046724e4b883e10847fc4e4799be11b46764db988da19046764db1883e10746d88ce319d6114c6794db1883e10746d8845f08d6391a6d8c41f083a392c22c8e508edf16141f4876e9a6718fc2494d0d8afa1f2e01a88e08b570ff410c45a78af2169a2d4c4e71e2d169e210831c89ef15e4886431d8b1e15ba01ac4f7006a04ae09584210b4e0c742d285a90add0c7620f91f1240a4452095c5ab083e10746da845b237236e201ac41d1b3613dc8fa920508a20074919845908aa115c6e58dcf195e40346d88035016604ac8ad8fa30ece1db4699880110ca1684753831d111900d627b923308ae47d4902845108aa373c22c8caf201a36c400e80151a1a00d491b8fa31e32026c6998d55036604e43e588010b42268a3e5d2210f9648d291bc4f72466115c8fa920509d6372a91ace911d4e179c215500d803a00548065233883e3672902c4510b96170c20f920523a636fa902d20508aa11442e585c30e02474c6e4520588a2172c2e1841d23a636da8fac4f7083e10748ef870123e236d422d8db8a3e3119c2298dc0a3bf107c20e91df1b6a11746dd51df88a611a46e15167a2ce107c20e91dea3d711c492351dfa3be337c22d8ce0a3bf119c22a8ce8a2cf11bc8b351d38d6219028bfd17f2505448e31580810d42049433880e72245418e11082230f1d376e1f6906289ef376c4d184f7131d469e31f91469bb7376c2bb8f5d131e107440087671d22456c89e80b30ca6469a8b5c4f11a4116ae8b585a78b4e16ac75d51bd82924a0a8b5c41d1b6d13de27b916aa37316a42d28eba9a43107c2cb8103099926ae4d5853f0aee348440091729bb7263c4d584d50aee10748dc89a31bb614fc8b951b989aa45aa8d6c3e5080d45ae2bc916a935713544d5916b0af2268a446c88d005a25b24d5c4d5083a160c6ed84d5083a107c24984950aee16748c2863f116726742a189ab1166137404b888aa30b) (ReplayFast.packedGroup 6 0x229c170841f09e2493426789850ae6039c2a19124804f170c260829d132e13ac47e88ab05c2107c013801d0996133c2c981050352264c4a781771aad0a762e184c111fa0b8420f84f5053a132c07385931e5215cc99a44c18ae6130420f82e109e2133c08280e70b0636c42e5933518f237522e1c5970b8517462ce853f1165170e2d5916b129e0f942b985c3111607ba2e1c679132e13d469044c189f6231201ac3c12359008e01a85a713460b842e185d50b06130401188cb126620542e544c18ba221d42d389a30b86160c2cf87ff1d0a1754260803505c2223c84c905d11e9223e2e888750b4e268c2c1859f0ffe3a142ea88a32132223a451c5d110ea169c4d18a5f0069223e744841f11460fc42d891690b26255a43ac5a70ae6268a2eac5d509821c7c01a85a7134615c42ba904711d5175638f85c3121e0fc42d389a30b0a1744170841f0b3e1ffc7448e85041a082c8bd80e721e226c428e8d9c8ba300d4260871f05c2107c26a8f4d208e375401a84c105c2135420f8f4d208e130420f82e109aa133c08280e7099615fc2e185cb9b62233474381228b87458c260c4c1006a39dc43a44c1806a0b842e183f51e9e130449e899c898315f471884c11d75170e4bb8ba70e3e0b842e885cb0b86107c013801d002a175479c84d31a36133c2c984d509ca06a404d88c1117a243c44789b1132e05dc03f8c7a9183169c4d188c111ea228c4ab83f122d2150c87d48c18b4e268c2c18035083a230476780e312e12e9e01a8e77133a0fdc49ec03507a60b842e5893d052638148ea4977926625dc4cec71f1ba925de17080350046232c49ec5a7134613742b98263119923062d389a309ba3284460857504c524ce73b80348ac30fcc2b0491387163bd246cc5832131098e1f7906a804700d417085cb00460fd4149839123a9008e013801d002a008c13148cb87ea3b32446c0e7053b0b8420f829c902b039c1708d031199108606b82ba853b13d42674035853a108426a85a71346205401a488b8a7e22322b0c38b20450a7640a84210b4e0a7486d89a309ca43842c9856100e521fe1f89168902b13a421046ad902a3cbc134927e884f26748278976806b37542c18034853b0e7400a85c3047e109c21084d50b4e268c2e5871f0d5a0a744a18640853b007400a8d89053a0352356c91321aa24ca01ac0351f45146e1f78ba689ef160c76744af820a0b9a213c42109e2109c21084d50b4e268c257807321bd12be213842109aa169c4d1853f095e24f42c189970ae6418489844af8b86172c2138641214e375427b862b1b45109e27a8421883e107421084af084e025c2af8494884f1c7c21344af8ba2170c20e887f0a3621fc2578421083a00d4465857d0d5a12ca43fc4af214e00d446546ad883e007420e863f18fa125a257c2e1083e3d3420e84b10ca610842d389a3095e443429f8573079a18068a59172895f17442e1841d11160b8420f8f4c884f17442e1841d0a351086170841f26ce1ab421386530b4e268c2b9860110c61ed421080730a7e12bc75d857f0b391ab6170841f083a3faa300c711227a0f344654427a1b615fc20e93590ca6231421080730a7e169c4d1842709b24814806442790fe0f342b984268a5f1ab46a444218b4e268c20e893d0b0615cc1e6803511b24d6486d86530e22218c3da8573083e10842ce853f0c02392c2978278a2470f543f4510d8d5a451a870c4d509ca437e49e899721ab160c8134cdf88ba11dc66f405b80b63612867c55d0b510e461c88faa8f970fac42642e185c210743e590cf0d4e4d62867c4e905c116ae08085aaa1930f4c83c4c798a7e4322470d327217123563b384c4918b107463c488387c610e227bc035118912fe1f0840885c319c42e885cb0d1e12fc46a84f705c2238471888831357169c4d1488391d6243c1f8857510990b862e884bf0b86107c20e82e1110523862e885c3097e107420f888391061f34445c66f0961220e25f85cb0ba21a3c2e1841d020a146e47090ce85c3172c2e8868f097e235427b890f0a360b8416f90108a3738c4475841f083a1f3426684b30b1e036c4d189ab110513de2e585d10d1e12fc46a85c3083e146c2c784f7099a0b8416f866f1c6240446d8451b9116268c26e85cb0ba21a3c25f88d50a3614fc33885a10ffe20147428739217236c420e93590ca61a7a445c5cb0ba21a3c25f85c3083e107444581050f9a12cc25880db0cdd39461f881ee91df025c09a44bf89ce172c2e8868f09d612fc28d867109aa139476f89a30a7e16843ff88051d0a1d3c39c8e5121aa3b7c20f85b1121e448c47750d5883e16c447e4e31883a15f407184b291ab107c2cb90de912f0f543818f3a8a3719c42e885cb0d1e146c46a889691c319bc9ac48979dbe16a44d18073132e23f485c886b1d2239dc898893c8a3717442e5868f00e619c47188edf0b52268c20f841d09ca125424990d5020a025c8a4857f0b26146c4708027003a06a420e841f092616a44d188b30ffe3a1444b87031ed1225e85c8896a1ab433c39187031f55433e2e885c3083a435433784b498f315f463c495d87aa104a447c95d111d34ae0e08d2aa1170ddc1de92fd233540a640f8e8b223d3ca679488aaa01b477c20f841d1b6e36fc22b8dca9ff315cc6fb4fa3a04e232a794c54313253abe2ba83c12081)) (q (ReplayFast.packedGroup 6 0x252c49290e512dd146e1e685850e3e00841fa83f312a625cc4d382f10a351046443899e81cb0e642094021804208a4115841107710086389841307760f441ea8021126e039438f89491192089c11582250e421bb44a3836b12760fac474c5830aee435443588010bd71c6434a859e81cb089c1129084804325fc20983d507a21c4c4b3871f044a089c35686530b9a1714009802500421904246848f096a039404b81650bd6196c4b7892111d1259e4b3871292ff1c4c114822b07721044113822511a224444b3c65b0e3e24c2389c7131d81226608082e28e271c4c11282271e36174c2e28013003622646d28d8d197219bc135839d0c7e027c6514899844a35f2389c3d507a2244448b88c3002600943898165113224860a88d2c8e27174c2e28225073a1c7c3378db31b16453418d8712915f08a411583d30771221e39086ff92fe22bc37f8886915f259c457488780260094867816b12c2221a37fc117219e089c009801b004a08942d4855b0e0205ac04d8b65123a245c4908899070a01fc37f49679966259a457d0cf115d43563b38e9124424be27fbc6790cb638e27fac65b11910cf62ae8579067931e63b38e9118f132ce6f388dc8dff32cc37f8ca49ef71e3c89c4d9d878e4b8a1abc5330a6a1b3c0b883569b37089c112826d118535c643287c10b8524e62bb8938924b196c4b7406180c2249269fc915022e4bd474f88ec997334fc6cc48bb9972102a2f5c65b117510a61538d7c80c334fc08b833f1b32089c6c682251afa089c78d8013003609ac6518fff1ef6027404c8ff71fea352c6d0845103b636746cd80610a2a34b42f584289a7f089c11293431b190ba61fc829305d20f6c1dc8303060a0b8406580dd005134a669f8c991ae207046944d3fa1aa32240dd8d3ea1ab06dc0da8cd89fa33f4440050a19db6232a84fc12521f2167a172c2e905ca041a84dd2e50ffd42163568910a097164c21f9148a01b0f8c90482349fd713ac25b4fdd89b216827ecc1770a860ac27eac10310d13eee1fe810104253ec633884ce9f47416426781711efb19c47ba4f5b8ae63cfe2a1817707e20ac279cd0f902493cbe2a1859c9e53141c0cd8536803f007c00c89a29e03150c8b64ecd8aea45ca157c0bb055e440275ec3c3210a102275dc43f04f10b8614982e09d2b0a4c0b782e185c63afc17082ba9d0f0e6c0f247498e9219fa725c3c1120600d2718c1491e0138b674485a29bcf0f946eac3bd0aee4b8a0e6c3e3039a082a6d8c3e50be90d161a483451c0136266b683471ab9355e04a80910051353637281972525352605580470029348610c8933875a08022e3c5c7071e0bf42e485bd1265346e3fe934f096934568e590e88c97192c30e85d6881b048420681f49a0712d47af8d84996b0f0c93a4811a50620448ad4c7b8b162e2240cc42f01be12ca2d7c4e71f76163c2bc855b0aa215742d7856f10321334434814507f6490a63cd15b227a02cc5d3c65322b12e261f88b2b9d123a14091871901ce19c48ba4ad18312064c2d34015802a3a524d8c0151c5926ae00a91ce934700549ae499d802a2b424cbc01523c5265600a934c9327005468a498f802a4842195c01506551aee00a86ba8c6300543184985802a379a4c1c0152581210600a88408efb00543be4211802a08424bdc015231125de00a926092e300547d84957802a3d6a083c015020d253e00a8fdc904700544114943802a45f249ec015213d24ce00a918e8d0700543414929802a462a487c015222123f600a911c83f300540fc40d3802a034a47cc0151fb1216600a8f3e8baf00542eb4029802a00a202fc45d10b2017a47ac38f1de918062b9860091d7160c42d88631d0a1ed438c86970b3d2336765917a918b1f04460c377080522f61bf91ee9167186494c48ab8d2a44f2453c06b0b7a3bf2451c57700ad16be00a84e70af6163c2b785af01be3d6c40bc1411d7a0eb40ff45af8af612dc25985af102d22361f183c10aea222e90681f490ef12dc2d784b2909f3bcc7458eb0902b1374786460d889243c22e8c3b707620cca156c22f0559169e00a80c9165514be00a80d1109d109e6a68ca5036a34ba1c6d1b718b90b8600a85f7225503560088f7c80470e3480e40158046263c4a1801480e708742f5803b2141008e06a82e1004626546d8402385c220542d389a300e61ffc1f28e890046160c213441f872a493a039c01500e615642d389a30b0615cc2e8441d877a426a170c2e10047169c011872285c301cc29f85a71346205406a82e1083e107426a84d910ee15cc26780e72669107622882e1083e10742748f4d0c1a14bc25846478c8e19fc3d0882c884f223410640d5802a035429f80150b4e268c65a857322e61ffc74285971d4a109a2e5c2930539009e0809108803b0bf481f4015935620542e583e50b06222c29f8027083e007400a841d0ae60f0c04c849509aa3c3240ac0231305172e0118875171221d42b988150ffe3a2445191790b95228e2c98eba911f1a4439148758ae624a240ac2e1083e205239bc57522e61cdc01a48158b3a16842bf84d5099517567ea88008b870ef42e145cb8046229c47c887f1309170e1c2840689830e3c81f429d87fa412a095c5950b55009e095802700e6008c380900d09ea1c8a095c12b004f26ac011802712f645ac01188f907e2) (q (ReplayFast.packedGroup 6 0x5600980149187004c4d848af802626aa43cc0131339206600989948efb004c4c947578026263a195c01306551aee00986ba8c63004c318471380262612386c01313051a0e00988188baf004c3be4211802608422e9c01312f5171600989768697004c71e4341802625c2172c01312ad041e00981068547004c4a142a1802624f2115c0130d0508a60098928844f004c4874225802623f2069c01301a5045600985d6805300a4009c921002501860fd81fd075a15a410b4037877a25ba012c3ef1d31008606c91288037135c8134013a292247401b88790026230c00d81148027452448e803710f2004c00dc3df0541004e0098e771221004e8a4891d078610243db82251afa006c0098229004a0a7c03087ad050e0a8c48a8da507fa00841724061806e21e4030891b044e36341a683411b561bc46cc4037a292247400d8229044a1c4c01b891507c208ac461842112220a1c21c87b91d22455406c83d911e21c3448b422ba292247400d8713122a0f8408ac1ed229224741128577045604544968911087235f484487b9054e235201bc229044a0efc1e089110842230a00dc8ed045208942e2892d0ae600dc48e801b1f360f4c05982bd0ca6402c46188af01ae34fc43c4037844e08941f183c3022a244401b88c31afa363475e840911e20a8c3db87b90f1e3a2406c85a310f20d2c150c061123500de1f1811512220f0c1f18585044a35f44c484091e163d241508ff7006e04ec3ab41158786089475e84090ca61ee408a92f307b6230a2e2c5d30b8a1c744989149123a08ac73b89110cde46a28a4c229044a006c7cd83d31cee0af405988c30ca6402a7cdc229044a3e6c00d4f1187b24552745cf111d1639aa8a3c0d90afa165c0818d20a27315dc75e512d89d60364944512b8b06443288ec59709a1254e1f78952a22f0fbc2b98952a2231614806504d9d0a3a242c5904d0415443626e9026a1f70bc43c750f98ce24932879cf330add43c604192a0a11315cc75e506d9d123a1481b904da11245ea80cc70304e53dc61e188bc84af3b6c12b454f8a9e3dc223ec62b010211f2795c22500520a6442c90191df93a5609c805d0e4918d602e80a50c690b6e16d8216975f0c0c8624ba180823e7c01481410a6d2e7674690330be608947958617090e190495e899c94bb157c0f54a5b904e210a499c04b0869237636f830506d91ea610a82130ad224ca0d6c011001a06b2174c3f9222e0a4c171825905d205bc3c08e950ce20ee41e9906d209a3efc88487a911ba297452d90e114c51ea65678ad707ca15cc3d481ee91bb15dc46e8b9d17462e841f2854303dd23762bb8de720ae2ec446e8baea1cb237459950e187ca160c973506d87f2445c14982e304b23a541dc83d3175a43841fc911705260b8c12c8e9520d943861fc911705260b8c12c82e90f022ae41498b2f07f2445c17182591d2a05bc33883e51bce4b7c5218719225e161c59b50df857e436e80484b4a1ab43cc6c24e9587f20ebc181830501a63a52842c43f1f2d40b61e08f0aa0070f0c9044ff787821edc3dc8e890ece168c0dc81f29a8335040da8cda9f9719c46c5484189fe3f2a40cc38f108110ae2be8818807300e42154ff588d247aa68cc37b1a313cd60358c7c923f208448f40878082021a794c5951e51007e008801e92270fcc4894ec18b1608224a7c3b5129d3a362f992629c6319948ce4e15878a4b721d2c2a720590b361669002849f087c1274369874a0da21f3c3e7245d36ce1e3921e90830fe442049ab87b226aa48fc61f123d26764bd899c9b370f3492a4d8b89d63fea6c4c3050d7d2ed626c84dd176934ce2c991c69a1f493c3db4d0b8526468265ccd330b3932ce06d925e9713036c15f442187b61082554c17105e23d1a4d3c85f0999267e1e083e30b0a3abc204811b1d1922be1fa88ae92ff0f047a44973877a20524b7c3e51551259e2a990650322441c25e853892a71374835494b872a47724a4c6791ee925060a88761870e1d8249bc6c50d8616ea46ec76710023c02394c51722f51bfe2a0916c849b091c12687288457237449b88dd08021bfc38e8375045600d41eb87b91d22269c75b8940927715dc1e08409127626224a3c3e3180124ee36087b91c620ce249bc4010dfe089449b86c10672052479a9282926f15dc8b0422b87ca08aa44cc3df240d08ae1e0822b044a15dc44c91d91c950a863db87b90f5a1d9c15084c4926b0f8c1e1858b171240aa492c8f710152486113822519721c0c78d490d8786469438748f3a29a343c478c4291a1123a62c28f10919315cc93b4899a5b6101a443c1231a1642e243ecc790f711c4e113822907fa22622e6c5830e31103e2b989888043174c2e2912c803700841fb83f3081e0eb4115822507320cd4199801b0b9a089c3758344803705243608399003600940d3871302be1bdc9188d9a868b21f41a28d891abd0d161a883451be121f670a83451ad91c4e00d802503a6069a2e6c021081e0fcc48d83ad044e08ac1128399066a1bdc356451b8ae62702208c5850469103e01083f507ee174c2e685c50e3e3d0c337840f11e224347fb88f2881f0084207871f082215cc1fa83dd044a161428d8937126a25241e4909910d621c474887770e223ac443e90a711d23fd228dc5d30b8a1c7c33785cd00423d0c20883f50a36) (ReplayFast.packedGroup 6 0x328455a49a98ae6160c2cf89a189ba31c24cdcb5112a62e0a4c8ceb106aa30124c6c56117f5159e2c18bef09ba167c3ff8e8906aa159c5ed49818b0625d44c08985a21a31c24c0cbc919422fba4bacb47221a2e0a4b4d0bf04be01d47e048098ac22024489492d9d0a49ca48ec1ab1a95241e008850a92030e6c92448fb87ca39ec84c48eb98f23cb2403c0cd0c6117ae2f58ef28d3b201c475869c91ef0f3c4b747fb8c7e1fea472c05d01de22fe3b388be91bf4b3498248bf800a0f3c2bb928303ea04e4019902085a30fc47448e8505a21eb2458c3d105fa42d40d148ab8d9e211e36087088b6b21c407387770245159e1c9924e883700142c583f1077a10243db8e850e321c5c304840f211217ac36186c51f5110662f5821a882b0e648f443a181c6456219ec3ad207d068e3b8886b22f640dc36781710ac105a620a8154800b001420c841b067a15d42c187b110c644f42da81690e3e26a20b4c65302d20cf42c180050aea106c20c910f1002167c26a85670eda21ac34a871921720e841f581f501661cac4808ea512e905a6458833d000a15d420d84190b063f942b3876d20ae16d445583f107d62404423896912ea068c0b448ab917e106c20c833d000a443c43585830e3215d4400859f0f62218c45589a8917f1c7c2dac9810b6a0cf245bcc490e31159e002833d0aea106c20c85830acd22a637086dd0229228605986531fd5226e2cb810309d613420b4c6e50ac100160b48005134122562be84fb0b26412c215856f01f203fc283802891271654272904b0ade10ac28382e48ea70fdc2ca87531b7122262c38cd290a735c49854005800a237a423c8b10a86266a397c44b082f033406f8028882b1cbc42386c6800b1054002899b0a82150c20b85b51112214c45844178ae6160c4cd890108361064829841691133b5c4c04853819a037c2be853f0c6226344c08fc3073a055c47681e881f7258406c857d0e2a055c07d477987aa0fdc3a6c7c30b2e09ac10c441787e2105a2dac5830ae623da055c0ab03c6486c01f80288013057c03b90b70a5e065404681e2800b22542c185730836106444980051302461c48083f10faa1ebc3ff886b0ee2167c38c812309b219c40738d8b111100160d9850d0b0615cc0048005083610641f283c30e9a24043bc85b50faa1ebc42987b710d63e942038717069206123a6c3e50b06442c3a6897512d20ddc20387bf0f6a167c99884d91111224e44a898d0b0615cc44988f7130116d620d84190f5e16d2449c5830ae6106c20c9187112522562c18573082a106c20c88b10a8a263444a889392020fc44494895a21625d41f58545131a160c2b9841b0832224e7f185830ae6106c20c859f09aa1ebc435884ba1f21c623e9c42d0ba51f4614380248f9f167c85c812309aa1ea633880e71ff5105619e857308291d4e47882168e9b06442ac815f1d0d16e6283819b02b63ef22d9c671020a362a20ac583082916360c481930a5d14b607a87a881f708041d680f504260634496863081eb03ec07a80288a3f1f0421c44db87ee171223ec3fd020e084a23dc0fb2205105620d84191fc90cf64d081698e42260420a833d082a22c42bc906708fa13cc2bc858d02d211ec45f84f30af2163426d447d89e615e42c681691e821bbc6d5847d0aee23dc2c3899a88fb239436c87d088f711f423d44db920e161c2dc447d8b1615dc2d94169916215ec833857b09e616344cd915502d20eb48b28900882b1c7420a44178e521de220ac5a90a5a222486789a9082e225420a853f130a22a426d8551116e147c3e7847d1135147e2c483e31655105e29f852d130a105c47d81690aa2264220bc8890a7e26a42c790cf130a136c03f84170e9a1f4c0598753024a039c2738ee7123a147c655452d9352222486785a9130a14b42d78985131a136c4258893114226761e083e110fb21f4204484b8a7e139c2bc807f0e9a02cc7738f591e4e32aa296c5790b1e40040899175123a1a3429687f88b7315dc47b45b38786106420d87b110c61c3c1f287af0ee21efc2dc85b322d2170c2da884b0d8d234e3e0803488f723940b48892882f105420b807f08f51f4694b88d28e9b01fc20a8417024e11ec3e8874c8a3f0114036809a82d3162428f8169103d26560ab86ba8f3b0bf43ce4431887e09e47a290590a0a141c354931d0ba610c417249938926126c02282268ef3106c20c85670ef2082a4c7c5171e4116d61f185b90b6a21ac3b887b922f6082c7c9911e930b156c2d44983812e04ba4bdc771024523de20d841911ee159a4bbc43f1f4525c663d87b68a3f106c20b81770a3d255e03e838703a1250e1e88f36864f0bf41c785fb0452408a159c2b3064d24f61f28287077e3dea498c4e71e6111fe1e7847e925b14bc7e980b0925301142468ec491170cac10b4817874e0a94445426b8b2e15f417288170add08c6135823092430efc4b7491d89ce133248dc91b19b609ac6f6491b84d209bc65d49179bba09d470148398162265a2f5c7bf0f6a1edc74283e50b0615cc2f59088906f15cc1e1896e900f20dc41c8e851d22201a48acc33154a054458d464f8d6a193a488c6bf121f15ac25b48fd825231f2009c013174123c60098d4891db004c6ab48d580262b42325c0130c95171e00985c68b5f004c2d7452f802614ba2d3c0130b4d)))) (q (q (ReplayFast.packedGroup 6 0x178c868864318f919d62b9858b07e213746508fdf109a404c776859f12aa301432c86550cea03a436987ff05a21ccc3eb4b37966e2efa5d3c23517333e2c8804b8d974e2c9a3fbc7f718dd014e21780528fef0b542b983f7144e171438a8b8d07ee165c10c80e70ae641e41e982cb13421fda5c6cb8d164d1d366308a270ae61d3259bcbbd1732376c59b4bef87ee2b542e24bc982be07924c8c99117012e9e57a8ddb158d2e36592895315e92b560ae80dd087924de69f893685ab049445e8b8d05aa2b541f284390f6e31ec5bd4ad584362b543db482f8cfe20bc3eb4b8d824a22f473b88eb163d2d462f188458d8e21143ec49a7828e00a24cec6db0fce1f6216acedf024a1c7416a4971934e45d216acb8d117a04944ce82d517922d444b8888285ab289c77982d50f6e31e456a42d5944e3bcc3db87991d12139c2c78c3f17de2e0c14380ed046a0b542b186711d7a3b4c5d34c798cb631e45bd499d971a289c092899d183a2f248c985af15e926765c688bd024a26742d783e107862b945938d5718012e36092871d1719352632f8c7d904e1f5a483c90708692e3609288bd171a39dc4758af4971b22f4092899d1a92049445e84e7144e2e346b88653251631f26b8cef30f723a441e1930b1aaf158c47d4d49917a04944ce81250b5e2c7a002c0051d2918d60028634926f001449b424d800a0932408c005102101ce002807284ab001412a4d3f800a49f2127c005049d002e002800a8e6300143984725800a1c92003c005000d1f5e00287d68fb700143ed4cdb800a3cf22ddc0050b751f6600287d8901b0014406472d800a1cb265dc295065531f64278ac698f30f0c0768e8e987f0f8c1f08b50971b2e0c4278c1c95ab31ec5a34aa7a2b24234773496f8d921b2c2e948bd98b61c84092464f8aee415a092c12518dd159e7488e151e3d04963278567024a25bc9008aa704361edc3dc87931d2230542be85732616194c8a880b30cba195c46483c30b0622f2559c7190c7e19c43594aa7a6822f9a4b7ca27134225ba4d5c573124125be41b8125824a316a414c35104f91d8608390bc8e9b30344a98c628c9f2ab40928a270ace193c58f829f18b615cc98083cf0b060f948b0887512de086c7a490890f6e07142f18e8519a643444148f188c9f2c7c76f8be723321d9c3dc87690f2e455c32b92230bc61d9405d83cf0b06086c45e8c0c824b193c092856707ee306c3a68ab307ee289c5928577005a30f482b81510eca3a1438f8c75213215fc10b8bbd02e201f43b04125824a193e76f8566824b159c5568a27024a193c38f8e77134215cc2c1859f10021d9c553826313552a9e61f8b33164d26ae57a8b3317f5193e51385730e3e193c165474d87aa1d32165c2cb09ba2fba4c2c3ef264922f60028e8507de0a1c3d687190e2e0aa411186b90cfa0c4c8d54125824a137438f8c708c9f160c4c2412587ee04941d5d0c7042104961cc83d10ae6193c092871f07561ffc40088051d0a1d9c74890b50f0e456c941913d05fa02cc0a48653231a08b445e88d91732301403e87cb07021a4c14148bd983a314c5df8381048e01f413e43ab8ae63d72092c39907a20492165cbc904c62fba092c3cf0ae6160c87e859f17922e3440088050f6a0fbc03e90b50e9e213409282ef05960eaa327c57315ea0fbc2c1906b0b3e213459388050ce2165c3a78ad500fa494c0924567944e159c3278ab3170231840168c3d070a0f0c1f1858b117a213c669923f0b86314460d867102e21edc3de83f91d123a143c3812322f6039c3678e6f177a091403e827d045e2fb414992e4916b0dfc89d464f8ace1c8c63c85730ace160c51389ab16f60f8c1e18815058e193c45a8689101e29c474184d509b232ec553480f800a15cc1f1936b1d7a26243db85e30cae3a1478c90b90d6a1824407464f944e159c4d58b7b18f2160c63e864e997718fc7f64c7d853e15cc51383e30786205474184d518fa039c65e91c504361edc7448e851e6a221a63ec3e30ae6048c82d87711d121ddc74887b710e2232498585c321721ad42f18a5b9f22296c363464f8ae60f8c1e18815058e22f4492805117ce4dac75e89890f6e195c7448e85206e3c6485c86090cfe3e9c3274c798ace316a52fc005079a0fc42b9859f109a1ffc4008e851d2245ec4e087110d6a18242f18657101d26ae5138b7b1356297a5f0c3c3222126ae73b89ab181a2bd44cfc99f111926ae1f8857301da213c4d54a5f944e160c5bd8981182a0fc41e68573201a03b44d5d1b7224926a658a911115e926065e4884f17c1159e513856713022e044d482d71cee2c924d4c02d187a2fb438f8c7523262c941ea8bbd23e64c424c0ca2718362e04650871f18e9159e5bd8585144e260438f8567156a15cc26e910d14be29c22b3ca2713022dec38f83f50ace0a4c84d89a88acf289c4c08b7b0e3e26ac2b983d50b0a0fd42b3895d221a0e645df91f3262230fa4d5ca2713562e862b982d7164e2cae26e8a5e935715cc2c28a27130a159a4cdc73510012606513871f1301263617e90b49303263473b898093232d4488b8b82931b160c4cd89ab0ae62cac60e8af509ba3bb42cf86cf0ffe20047448767206e264482b817113192cae6508c7093372b1c2bb899a87170e2c4584ad181c61fba4d8c5851bb644345e449ab94fe) (q (ReplayFast.packedGroup 6 0x488440044b189d2132a218c555096108de400880b0f821fca056cfcd0b2639dc11b80ad0862287c4f283f113aa285496f86dd0ee23a243db87f28863156425885730b2610c42c18c5709b2167c3ff871316dd12c62748593087e18ba218c43109b22c6c4cf8b74886313a46cf40ad846e15647e68e7703223ac422585f90d9e02b42c18a1f13aa28541f292df1fcd02b67e682370ab20644758844b0bf21b9436784311dd215cc2c184b118ae13642cf80ad22bd17e633581910ab2436469f8e9701c24542258cfcd046e160c1f2855903223ac4274866b122a0f0c74a84b10d9e39ec7f344b1832215647b78d3f0e1214142fc84b09d2b112c2ac8191166e0dd43788cd31ede436433885051fb63a5474b4eb189d219ac2c984cd04f2043c0848507133200a2722c0b30c4924562ac8191166e1bb431d8f6f0a0a21e211bcfcd0ae6164c11b853f122a160c2ce87ff1d123a1436e89af90ea2dba48ac2370dde39dc0518fcd0b2619ac2748915099a043c0848999044e3ddc014499981c2437a48ac6ef0b2614a4224844b042e08541d98109135e431474a80288fa736fc6e5845708ca36dc0228caa846f3f342c98237087e13bc317c63f260e124c3e9907e8a6313bc21f85930862089c08484cc846f39dc7e685730b261434722823709d23ac40b3862f122a2dd429887139d123a1436ed26b024518be26c85451332293a298c7651cda2c6a11bc0a30b263b3438986dd0dc221e42748237042e08541d9810f218a3a5c07092f6846f13a436e86e110f2164c0cd81a10a623a5c2658237086618ba766cf291d9a1c340d08e969d9b13a433580e1096a021415f4eb1814634c46e484d912293a6651582631415116674c8eb108ae1162758cdc308e232a274ccdb51b7611946534e9785ca26c274ac66d01c212f426384b51c6210cc08a4e8f875a4012743c0e10b2634fc29b8e870a0a10cc3368115096e12ec7184e879a7e14dc25c85050cd93a0e022804f03c539160518e449cdf3d448904e45811238f469849b19362033c0144e3d93aa26fc0a88a149c2b136426e8c6a9c070a5c16048938afa224a6f6c585267137768448b6e9b072e5c59a8ddb177536061c28cd298db0f943ff8c6d10151e761c7879c9ae324243914d57887e353269fc56b20353486328811498f719c40f74c7985fa0dca336c66d0cca04524d8c9b10051314e1f285c2987f3ce42d04c058df21c1419b4bbfa1ce3fd46c08e4497430f94056c3ef01592e3617285071f5a09e231ec6390c7a045259bc4490dc214e24d8c859016126be28292e90a6d1afe28286be935326d413c4023832e008a4d0c8650f8232d24c0c3bd1e1923061de88c081bb06544c040cb819603722dac5b5109517fe15088790c7617fa4ccc5851e0a167c99d87ff1002202c0758e910f823a148bd8e890b46232498593550d6a178c3b980069323112c29c4981831600a24bac18b02ae07924aac557005223b486949058ab23a1a480c4ef1095234e88283b3220e064408486bb132a4312218c4ef0861231612386791d2e236239ec5850e7a1042458c019089d22363c983bd07c20a1c942930481bb0374014475d8eba002a418c38f2039203e1de88c48fe70f0c910911e8fcf178c434435f9002202c91088d285b7061c0ab82da86030f1c0fa42d58cf20a1c1af885a85970b2c86782d485970c0420082ca860331bc16583c306020b1c51385730fe6160c1f288152112103c20487b71d0a178c78c87190d6a1824321867f105a20c466d87e70442241416886da8fe73b7c18047db88fa15b40ab8d82860331bc16583c305aa289c3918691060230fc20487b71d121f6c4078b7a8fb70f0c61f84090f6e3a242b985831e1a4d045bd820d1352046c4464301944e0c041f286750fe50c062b9829f04361ee474888c9261639dc1f288b10fb615cc3dc8e912616232414f83011161238e1ed9322901f10444c08955101d1fce58f85731ce62f9a3edc1b3078610243df87b50f6e3a14844840f0bc620dc60a8999186e13642c18ecd0e321b0c2a5867d0cf61fcc3ed4301a112194c1e184090f723d240a4840f0d820f5c3b3915b01660e6c480922b216a0bfc18091510ba60b9427492ec91631edc74285e30d222bd447185830e2e1c6435a867d0cf621a663e8f908feb3adc7b187f4900f1714272842f012a12723fbc4171dad1a4e065856b0d7618c40a342cb8596316c38f86928f3f0f4c3bac39d1e751a4e63782d5144e3b7c349474d8f3e1f6a399c72d0fb51a4e34982c70b0625d44d085730b3e20047488be7226226bc52f46938ae60e741fa83d320f225742c186930e6a20042cf84dd17422e0a349cb2716562b1a165c2cb0e3e316a198c767066119d62cb87150afa09ac43488071a410c9e1eb82fd031e0fec884915d10320c9a165c74d0fee289c4c882cb1836328463a42cb944e1fdc4c8858b07e215cc33a82cb13620f3460e89af01da1044143905b0ee21dd4012878f1d221e6c33e867b0d721c44167865d069a267233ac2d50fee289c1ce829f132239dc5c6867511622cdc63883cf0ae6162c1f884dd19423f7c426859f17f61a4c3ff8801100a41343b38e9124421e1c1228db304fd19d61e785730b160fc433a8c1d135e314c076841120b61dc474487770dae1b4c74887ff10e23a9c89e859f0e32) (ReplayFast.packedGroup 6 0xd8e2b98a2b1446135c74c43618eb20d8c1b08538866341c419844a1888a18e4250434b8b2602b402483d30ae6149421f855513ea381494785830696104c1fb89e50b621ffc2cf84d51e0a4abc25d434b8de21c0c80c868706963c6a293c6790c21149602480ad0ae60f4c05080890a4a38149479019229e1c046d0452593e627e44f584c389ae098a250c6e10c4d050e21f859302862cea22cc0dd0bfd0d2e034932084e703ac074872c84e30964358418b91da234204cc5050131050e21f87cc822706745d740998dce3622037d26905810196661891b122d012605680490e0a3eac05680490ae61c0438285550ab214fc38f83d300ca104c70283dd01424a3c8a78bb5165a4d4c8a78fa114862cb439e8df7172101961398109021e02b41fb85950092155438087050ab214fc38f80a12216085c46190bf0a4a14a40cd914f176a2eec2d088050e7201947da84a108b22eca032c67109863b94350869f1b261f4c2ed8064809302b4024806f013102be14983d320ee1fba04cc3f5082a0a4c1e98fab07261bc41ce814280df0124089827280930124056871f07a6062c03791d70b2610fc983852700ce02bc04c839d12964a0483f84e50cca19b4338863d166e05c46c1827109ba0d2a293c049031601bc21f80ad0e3e0f4c83f84e509361bb431c8f2d0d1d12ee70292812032149a037c0ad0092461c2ca818b07a610fc087930700de23f499080990576011414b863d09ca124a037c3f700dd0d2e7ba8b7e84e3372c6d682711b2501be21f8593260e41fc272925d093610bc37686391ee61a1c336856b0a0e01bc1a58e6e84e736e405641f19a764ccc0e381c51905062e8258048823f13546f64049815a39dc1e9818b052610541fa81f1073a09cc08f853309760124261859323aa0c2442b453385261b940cb90d903ce0d040238782809302b40c58e770e3e07c41e983f504e6047c25d8049073a164c70a93070a660b7c7a245339196016c8a785f30bad12ee26390a0809302b473b871f031607c41e983f504e6047c5da8573230e160c2cf8801073a0fd420a829307a6164c02488cb23aa3b6c2de86e10c3214ca024c10b0b26039c14984c70d1a1a2c98381150bee01240f3813f258501262b9817101ba4d4402492f3157109ce1498cb7013a010c94e411f9e9e0e741fa8415052609cc25d8d4d023e1e9c0ca81e684e70e741fa811904e61b940cb90d903ce011c77d42738d620fd4149811f1db6065482c41f1815a062c1fa841505260f4c2098e050de23b7c0a1418b815a1c7c0c580e703e2461c1ce894b25624a041398e150c2e12f42b9914f0dda14e40b893510ae61abc5a7461792964a046d68cab04de364a139cbb50ae62cb41f88dec83e3062c056871f07a6028413984bd0b264c1c0f887f31e0e2cdc29c8ce10cda1bb48f0862f229e03841728d8283e302b438f82730316130c0508393251e40640f842738142062c056871f07a609cc3a587f30c2e137426c8aab00fa331c66781bf19211fce2098e0507ee307a3a5c273014202b438f83d3176a15cc2098dad1b9232ac1fb81c7148509ce05080ad0e3e0e4c381928104e6470407080cf1186360a30bc61723764a0230bd14f00b61bb42f990250a71149e8eb914f11a21bb493285391226307a0f8ce15014215cc4fb8cad1ba629945ca807f03e1129626c8c6a84f309d46c241f184c629620c5c4a5129602b48c3871f03161bb430a8ffb09aa164c86c84d305d615cc4d886170a4e3a1a0c5c0ad1cee1c7c2529187073a252c940818b09aa15cc3f9807b197a216413c81e501660524093874b0e9e1d9c40281f11d2932f694084d50fe60bac04e804103ca149e0b886af169e1dbc6014279815a1c7c8c3839d12964a0426a85730fe616fc29384bb10b2079459b8279008219b42b584350971216633884d502e23cc23f9c1e9229e05c4596876f0e7a2e420c5c0ad0e3e12941ce818b0b263fec26685bf0a4e01b429d864b0fe602720c5c1e903d604640ca818b008e26c2252c0ad0e3e0f4c0508cbd0b263cd430a84d305d6185c32091350be60afc15e80e1094a44cc42c4f35815a1c7c05083d31e6a38146dc9281229e360a79ac5930e3e0e4c594928f04e6360a30ac5bf0c29330e48d8cc29e0b10fc2aa85931e0a2cee428856e889b1134034806b0a721c043134b2d965a098c59d4f318d5e3dd45a74f2d9ea201bc4c84f058ad610fc75d8f730f9a1b9460f4a4394b21cf452145f7858217dc15d4e0380d2348a347c5270d1e19b470141438b26050c1dc41a584b206947d0430986120ee2670c53d0dde14d229bc7590e0218648fe8f968a674c343844143861214cc29b844b0285099e76e87010dda186413385388d5f160c2cf87ff1d1210441318b7e87cf091c1f345ff8aae3aea265c47908da3382056cfcd1e0a02b47e685ff0056156426580450d5d3c160569075257a3c12794d13306813c5617e86e507f20e3c0119023066e44fc78a4f058b2621e475ac5d3089212c2357c66b073610c426580851d4641522ffc0ad1f9a00ac21880a08a630f7c1f08a0689974af41eb85930bfe2cdc342844910ae06440ca84cb136a1abc05744ef89de3ad42984ecd88322dfa27bc4dd09ed3ac68c0880a9d2b167c2c28ac49cf70e546b849158aea2c4a3f9c0e1096918be90782be8bf3))) (q (ReplayFast.packedGroup 6 0x10c46194f2ba09e1b9c5fc83df17a2178c32b85830e323c6433e86b50d8e20fc4b2880c84471adc11185830e3219f44224a898ae616644dc8a69209e248409284d908622a22791c4ff01b619ac86d8cb28a033d9c023804102590d9628083649e0f15dc9878751258a015a782c50126e9378627f932c934f024c0ed89a692c7258c6f086291ffa40e48a744b99eda12e2681cd85215a340a77bc189259d34c61f18ef30f6e1ee4744820d11ca082a67ac3e3074b15dc600430f89d64254477812e861b0a1c32d830f061a0e948174c7787f240fa43bc57d10ed1cae8ad8e891d0a02cc39586dc86d3039c1b4488b87f6222a187d0b1061e31dc15545678ace1ee24f7c4cb13dd33ce1d78146899733cc2658cb699e7119c239847519c932066988d25037a3202674ccf51bbe118467449ef93de33ca566cb49159a2d7a772d0bf235e04ba767c1ad1ecd059600681648287040c0a1453d8b26037429e4ecb80ea07a275fc097225103d6883807701e90016002901e85bb0b740f044af8d1212ba485c90b0069398689985a688f713fc1fd847b042639840994eb99d123a142c986dc9d3b3db47fe812c9a1f04142c98d0e9d2b26144354791850e00940738ecf1d2a1e4274cc4d5025d3a5626a90d69cdf0e547374e618332169a4b1ce0f2076378243bc87712c5343e6c5856f0a0a175a566c22f167112e67af90ad097122868d888a1055122560738fca90ef0364275889510ed034e06980931cc126d66878406864b13d4192488d845e2ea20fbc3c10ece22340fb49a985262b32477c0ff0051095e76d89b50ab2164c12b89a889e313c447740d3a2ca3f541da8187031a18c406990949d0f0f9474e4e6f832e4a7a730cfd50206061c0c6892d81a604b2443c92d110d393600a81e8959b009c5664e15811a00a252ec09714b9374e0ac8161005136e627889829b4305c49514295852a42526c1c22104461eb269dc3cf079a28c234dc6790d35341633888e099c319e44704a2f945e0e0c51a46bd8d7a4d52119c1490465330e94b8a6a99831d640738fb0927b0ddc178893c8c4f334c313886a8bb3176466d4cbda52e28da65dc103026532de7268e6108de33d2648c3c921f5204609c881094b30df452c44ed89da212a641c5731fb115962b9930a855b196c8988f63055905e62a1858307d61b640bc85650be9307e76591308a43160c3b287670eda3a144008865217249142cf4179a09e05e42904bc98da61b5c42247b387de08f43d986d10daa2ed21d4c75704050cbe1eb83fb071e0bf4849913f066a4574871832f04520ea2596c5811e5d2b361fe8b2c833f067c5664bb58f161f621d4ccbb1fd10c861c489ec84670ef411791b107520c820e5cf53259e05aa09fc13f02d5067e1fd838f05fa438c1eb915d0452408c0cc819f02e23bd403e81cb02920ccc1198f2b233d26361c7898c839f05e40e745218db214825d9c10906552ebe1ea8e04972b0e4c7d54b3b8ce24bb2596c10106523eea55cd163158d29960478130890312042674a438c6e47f24fcc3ed1fb1205e1f2930f078639f41688817227906962b98c00833b1b941fc83d9071e171c17e92bd106206947c48115033a1a0c2fd8d0500520cd414c832e8e7327dc3dc45d5878215d42c283e30e72167465c85d5056127de748913093e70efc45a49e7845e196c6f4438189ba43f20e7c07d0702073a4f0c585221926564ca90fc9363135431e47eb8fd644c24cac4d512871d9c31e491b82a6053431a48879d0a3a2481b888702e248e247ec3f91e6d17de344810511f90a861fc83db0526035c75f85f71dee0a8411591fe8e730f0448d8739223e1d940df8e2c923739b41e08739038a447a48bc88315b9244e1df8aba8bff19c408285fe91fb13d468348d18ce212ba31cc17507d218e2462d1330051230e0b88d1c8ed71dac874485990e2212a42bc68f0ec921461e98e048fe710fc30a46698cd246d23e9c3cf07922afa3d4ca7d0a8a30423c1cab10a8a31aa370c7ff0c2b164c2d845d5836e1752277c43f09dd14de354861484cf14dc133444d8dc211323a5c15d13291ce62ba8ff686c30d84940432f865e4a9a396c39717911c6e1f989428dcf02b416546b189023ae22f3c06711f9171e1fc85c68073179c01c4049822e01221abc3eb06ad0936110824c8d5f0f8c91f42af87960aba350c0e700491a7e34284491e891a3e742884a869715cc1a5468b8aea0f0465c4665870a0ef465c463d90d61dc485c87a9024518be1f8862e8c73054468e462f887e164c7448e85041a082c073817124762144338871b0a79189e1ba83308c2f174c7fd45ff89e248ea2f9c07f187d14b61eb8330842b0efc791414389e2050a0b1c5950b72058c06880c501ea089c10a41638b2a16e40b1852d044e03d42ed416387b2058c0fd45db84320ed405845d1879206ba277c5550c7e13bc66045338de21c1429c434b878632e2056c53306961e7c0564533815a0d2c1fa8293009215cc2c185330ba216742cf853f0112279426a843f20223e8c16f924c8ba31ffc97289e48a673b7c1a543319d220cc21a5c0ad0e3e0d2a1b1c043008217444ad434b809202b41a5918707a6252c1ce855913ea0d8c825907f01ce420c3388f510d1e2cdc0b88f7513c2279c46289dc86c701241b1452592964a9225dcb370d1d) (q (ReplayFast.packedGroup 6 0x180438790630fcd227e024889f0d420fbc2c1857505962a240f7823d0b3a19e436c880118be0f444c68c4e966f15d416587b31513150c4df8a7792a62ac2350c0ad0aea1a845f5895314011a861f785830aea1a8487f81ef0cf228aa350c6a10b0643f426a8a768d430a1c2c180891456412c33c86a094ef0fbc2c1857512a6440442b8782913f012444f8b3707de1a442ba82cb079e2a248b681ef047a1804400867b0cfa1b4453b4b3785962a243d9c3ef050e0f2c2ba916d03de08f430087ff1002202c33d86d90cba1eb43b390630f6604ec0f94a898b32296638f838c913f0124056879d086229645ec83cf07de160c3488575113e07bc11e859d0c0219ec33e86d3100229de74890630e1e178c6a44a5988621e742c18a59113e43fc50d4a598b2e160c218828707960fbc2ba889f03de08f42ce86710ffe43ac3cc87ad01ce49e244fc71f02cd181e26c90fc809301240c68607113e0f9452c8bff14ee2a245758e77034a2f0a544c3e500920f043558a5b8ce2226a52cc049031a181c44f804914b2451c5754a5987820124303889f14ee13fc1f286ab0ce2295e081911c948715142ce462581b619ac3128cb293f7413c53c489f809206340248607113e27ea50cd13115b527ee7888af2913f181c024889f13f5217642e913093f72444081859709d6134433883e50aea07ba4a6c6530c01244653e85431829242615192170451227e30380490b2a040c27584d1209619c41f285750f5207ba440c3bf17e1189e46c8c4f209e2c9a0f1c0db0782160c1eb905f0cd20edc14b81e30ce2189c2e641e381b613fc3358fed0c6e1bb437b8911022903d607a816103c5219e27f8cc483c703d40c8809303c50636081859726623f540c3818d09d613342d384d11b72217a303c0490786165c08183e109d6134433886068d5715d42c181ef19a617340e286aa8c0f181c20448458ce24b42417c5730d1e3c2c1df89c8904f2fac59185318aea2112157c287055d012620c8048865f15d41e0881480930124413832f0a622f0c39786e6905b4b2c5f9472f87ca15cc4174531904e01241978573140a0f94739867515d50cbe3978327105a28342b98531065d20b64168c188e5f1cbc5068bcd0ae63fcc57c884587ca39ca397c82d13f60e6c39782cb108a3c6482786cf1a1a281a422c3e51d0a4c3a397c58307ca27ec0c885590e5e4c3a416c39b07ca19fe2c185731312422410d88370d82178c3db84d91d0a1c6478c86430d9e182435a867f121220b44a68cda865f0f0c1cd86e70b023c2c4c48f210a821b0436786d9065e242450c482f878616044178408904f209c3738581053e0f842b98ef3105f262484487b71d0a178c79087190da2296a413c827105e27f477987b71d0a0f84844865d0cae15cc4c488810b061c6478c867d0d6a2112417c82f0439210e8278a1a905f01241f0857313121b041e184090f6e3a14417483f88620b2a417c4e90b2e4224329839b0b061c6443a86710a7e4b4425886b3103207ac5ce8338904f0124413882f17aa15cc73a8675160d20be4178675009120be20081af097e1ee43b387b71d0a0f84417910117a120be84488370b061c6432984d509b219c457f863f0d65209e02484010b321c8c41382cb0b060e6c1f083c3097e1edc742904f0e323c6433886cf1a1a2f642b984bf0f721d9c88082870f6e1e647f9839b07c23c3426a859709a2039c167824524b62c2a413c58307c206442ac83c3097e1edc397ce850e323c6433886cf1a7e4af42ac819107362cdc968822510322e3495691508093106402446c7a0fe1ea2347c5752059192e167840381ce4b421a1c4e905ca1cbc87584cd0cce192a024c04906862ac453e83e11de61edc7428a8b2112194c1fd8599071e1e7409285811e1e135438c8f190ce21b3c359902314863bd21a1c0490b320d0c20183e5140a160c3ce81250a860d2c1c489ea88070d0c02486c708060f942c183c30ae6166409286e71786248420484d509b21edc3478bf68d8f16643ce81250807150c1f2858110cd0d0e02485730b323bcc3df87b5165a442c0924049809208762008fcc8093012454a83e5009208741c48b911de6103c4139088843b0f9402483c32232101c3db87b90f7e3a143c98e910f6a232410e8c02809301241a1889f14b20df62c183df078615cc88c8403121a334c2f187b70c863a1478c86b50dae20ba1a1c3df078615cc1bf8e6b223224343db87bf0ca6178c74287b50b0642946698f190b3e151433886090c861ad426a86b30d8e18fc41f894d10190126024884315120df4610834314ad308637386d91e410d0e1ef83c31de60a1c3db8e851e320d0c3d64a8987be0f0c2b985992232100c48686530f6e1efc3608e850f6a160c38c904f0b3e19c409286e709aa4af4359863b0c6e045432883b707621c0c8f6484387be15cc1bf8e6b22322434413c7b70f721efc74287930f6a08723f0c5451fb91cbe2be859505ca454439784cc843b178c1e185730b061c6478c91730b3e19f433d86b50a8a1b1c41f8843101a209c3f08221043e087486884df2196046c15440498ae616640248bf3184e2a1477987bf0f6a2cb409284311842151443a404998761664795837f14ee26e477987b71d0a413c544804902493cae1ef83c30ae64464201890d0f6e3a147954f2d8a8a) (ReplayFast.packedGroup 6 0x7ca133c39707a2082c106817101ce078416e808d01260edc41c41d58b0a3a243b985a3041a015c725817b04cd067e2ba8af2803b2fe40ea800f0e3e29f45a782d3003a150c60a839905a60f440cf8af306621dc40d188e91805067e1cc83d1033e300c17e81a31d2242d450c8af8833f05d47ba86710d8d00761cc85730b0a16740cf87ff073200720cfc5850ae616744008df707a2067c1988aec85a7161485382d30a861b9c60c8a0b221a2f1a169c573214e37dc1698f3f0dcd0b4e2c285730b3a1ffc74483f10bea40dc36781710ac2281c604910d178900761f9801c833f15cc2c28df70b3a067c5e28c0910662002133c0330c6907560078fcd03aa2444129c4310f5107565a7857303aa302a11ec1ef24e24492118c98d1001088e329912c839f277426e8b54833f2af47fc8aec824b394444a912480cb137460c40498ae60752007c065031a01940078049024a2fd4502918717f616040cf8aeb0aea1c7c5ff84dd0b3e1ffc742904f1059067e007804900ca04945fa8bef0092003c032812517ea28145e1819f15d644043b6886522621c7c5ff419f801e0124032812504462fd2092d2b3181502467f98af280cb0124007806522c6302a032c00f17f20194048800f07a204944db8a830ae6160c26e87791466464c2cf8a670ffe20043738e85131a27ea092ca0b0ef20f4411880ad0dce150c0e7880110061d8c0cf898d0249067e2a18179033e2bb2118c1f11832464c5e341f195f244ac56d41cf8b42137457c8f011839049660181cf172d024638f8065801e0124605402f8cf21f42007c00f22c60492007c09100ca00bc0078049142227b40568a2703e213dc436886f0f561e6c1fb85972596085c10c8a0f02e2039c36c83e68317094c1694065812207c488b8c3a801f0244032800f142e00bc0248a11230e289c2c083f713fa0a1c33c92c900490196007809100921c7c508400f805e04948c38091073a0b2c2c081f10446136c9658011001e019411884d509b21374201881b265a062c5d242318aea43f41318bd484470e7411841f18e3e049604880491855019656e910d160d00be0488223005e39dc03289b9222e2a42032c6e70a8601942b98527142d01962a1812509ba0192092c7e7160d01962b98263187500be0488049005e088c0328779064e165c1fb85991652085c0738109047a100c27281f104ce134c2a18125087e264a269cdcf1b921a5c2b9861084cf2c1c5ea86a1166d08f62a284d30b421ffc74285f309ed07c619385990a7e15542b98125165a1ffc74284f707de184411e88d90cf61b4433e87d9160d019638087030122088c024802f0ef20c9c5cf903b04ce019427281f1090e12347568fb51da212d20f8c0a303e1019605084030a8a0192201c573080513de46c8a1689a7135c26c8a168807284c4a98c34864f26e45488a69232628d2157c6ad1ffa453a133c6ed0e02099c3ac8ef9059601d42a18dc084630fdc4ae42238092024438f802e8423165c3ac891f096101c60389102805f2844543802f0dce150c1088c3111b213745d542118a861a443f3934115f900be5088bcf005e0e8c618402f94222f3c0178afd055e0a1c05d83cb0aea43a43b48797055217943b28e8507de1dac9118657044500be5438bcf09d2165c14383ef12be15f40d78573042230b42a18b2d03de17d430087ff10022014338867b0cfa1b44329865d0f321e4c3a792d1101a12dc073877b01660b3c1548121005e08c2108c4e9150e160c2188c2902ce01fc26c81ef0ade427c33880e71fb5050e5379193156102460a1818d02864acc0a180490122084450f857509a5025642582ca812301240a18211080602b41658a1f064e1a441cd802b0fce15041eb8c4318ae413c048809510d63a5c17f90b48807012450f802b079e2f7c03d83ef0aea440405d8765081a3a1407388450b990eae2a0859a84234acc7f98b128333150462b41438092050c0cc916304210cee33c865b079a42a489842119e222c4a0ccc1430092066419d8a3913760eac1088aa287570e8c73b8a6c84230d6410880190b2e13a4386826b13590cee0cc840306b20cec1d582cb0a860fbc2b981ef0ce20d6413592d086770664201859906760494056857309a628845c889fe89a7254c62f433b89a6150c1ac81790ae60fbc4a9823d03de313c367867107f60e3c47a8fe917660cea269ca2111b221ac7488e77226227fa201c3ef13a215cc4a98b1909a610c4588816700fe13640f78c3f0ce2100a269c9d112a62c642cb83ef162a150c0bc823d03de2c24367867107f623d43ac84b087574af42dc83438b2a0d0a0ccc199179a28ea1d1c65b09ed06661fb83ab03321e740568399074627244e7843109d2274c050881b21e2271a1d1c71f0ae6254c59141998e3e0b2c2a183ef0b060e641e883f700a21ffc4008e850f323a4438b85cd0c4e1b3c33882fd11ea15840cc8573048a0cec07382e5227e1b041d1433b8b2e134426984e506752f361fb83aa9393275c4e48b91983e23625c6c9d7226227223a9c57d1f861d4c100489fa09e2a4a0a1c89f0092050a544c38d14af10c40b3414387de15d48b1859909d6295c33881ef071a050c0b347e787de15d40f7823d0cf619f436887d98b0643fc3f345038fb21f5c28187a31fc91f9e2c185750b3a200474881ef079e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8a056c1690e3e00740b480ad066631c41e8852f06622c7a199c00f003a05a40568397066514be85382ca872f0e5c5f383d1073231c42ba84d387960a1c1f68eb710b6218443187ad0f2e39c41778d9b1af607ca1d1c7eb0b390e5e16590a7163d0cce5c182cb214e0ccc5a383d117062b1c198c399066221ac46c433387a20b2c8538ac7079e0a1c75b865b10b6218443187971ce20aac941822d02920e647f0833323922da20f0c4d501a33a4431e40c5826a04cc04685a6815b02b438f8168815b05a42da83a3003a02b41cb80c500ee0fb41e884eb02be0344591863d17d60f3c85a82872571057e27586c681a313ac2698397018a15cc06886790c7a3dd43b38171237a2412068c2630c7a135c748913115c1031603b815f216e0314068852f01ba02340f040ad803a0e8c2da8ff3015a16143508573092a27545008679079e196c47046a194562c8c5d38bea8b6b0e8c35081690e3e007485383d109d615cc43b85b50f0619e431e82631eea220426b8aa49103151458d898d02ea311a2dac3ed09d616142da904a90ef15cc853887701ce362c338861090ef0fb42c2820d224a1ddc2ba887121762c8a42cc52103e51a860b4801d0e3e1a82422c4e90b2612c47698449105b08948a846a18ae61a842c980ad07da1614416882f0b3a1ffc4008e91171a20e62be8ed72266105c22585b0905b20b4221482f8b0a022482584e50b6920b61f68585046a1cf424a87bf8eee135442c87828d471a8c89846c781b604dc14a85f3812638522f5c3b323d9155e2d39094864f155c19384fb012e3afc09a852b91e207a2266c5f315950e8e0b4801d001e1c7c1d144c3886220ca1d1c3a3214e0e645bf88d910d63a4489883d1168a0cc456243a3815a2dfc5a283a313c90f9e1e0858507c23bcc98787b91d121d9c1f385a288070fb42c2882e85f30f3c2c291250562167476c82d282d3130c00e87bf02d2316c16584ff07da178417c84cd080620b2266c3ed0bc20be41cd84ff163e00ac1e1840912761ee41168d1b0f2617ac5f342f9963e175455642f78afa44b406c908e82d3130c00e87bf02d20f0c2c983ed0e2640aa0b4c4c3003a1efc1f684cd0ae6164c2748431105a14ac0d9894b17be2c4c621863d050e0f343b38e910f1e07cc0fa8ea7227a0be417b80330bc605a2295c58502ce167438987fe899b00741f683d90afa15cc2c984e9086215bc8998839073615640af86c7040614ac26648398b2615f40b391251eca22bc07390c28f7f003c3df8b7a902313fc06d8ebf0c491efe261800f003a15cc5b783e109d210c440887bf1de61ee43b3883307362b146ee893b1b52194c722483396ea151452747bf8f7e3bca416c6250dcd1efe2b987bf0f6a45ca408c4310ae64d0433f881113c9133620b933f099920465ba8b4509b224823f3d36909690d262ab83488fb33c2c34789128fa315d456244c3898631c4261841918b51eae6008ae48f3b0e3429345e184464222261c00f003a130c62f85e116fd1df62c287b70f7e3a243da820d00a2039c82587828bc315cc1e1858507c23bcc82087b709aa3a24742820d01ce17847fd45eb81662202261c01d0bd6130a363c07707b215f41ac815f0406033420b80dd132117ce8988aba8b7317bc38444c3801e00745b785f30d8e01dc2dc8559122a0d242618c56869313ac1a446c787da16142b9852702ce412c073820d0eee21c446c467f87b221da30ac85b10c63a24738820b1b424a0a2f9c00f003a2dbc0568573092a27fc2f2c65b079a338224ac4dd0e79099e2ba83ed0b0a0ac4892859d00ba03bc4008e9104cd0d2621f80972096125407f80f90be5099e75b88be83c715d459141cf8b2613ac861409181b63afa00ecbf90013007400780090e3e02441e8839b0ae6160c0e783f103c645c4428826706621dc440090370246167c2ce817101ce135429f81e503d204cc2c6808d018e1df2133caf90bca2bb457a826709ae134c57842678b06167c776876f0ffe0d241a889790c29078e0e7809107a21b9c0f182670c4f26340d14267a52a300a0f1c6e7252a2bcc8918c02839f160c2b9809107a20e6c5aa81cf22e22af419888010b3e036c26b8ebf1699073e2c1857307a21b9c0e7859f0ffe2004742904f1696448c4c68abc81231c7c0f180910c4e30641338bc68c4f2f1c2c28c19221a282a2c6c927012e052446181e884cf0fc41e785850ae6196c75b85212016216c94180b31d12052413342dd8b0a26548cc41e387362cf45aa8583221a006c89889dd169a218c7f9855f124e39c48de8abc801300740048c0b07ca1b1c16e862703c61632313c419183116368b88af285bb2564579899f141502961f485850ae616741589125100205fc3b388bf014a456a004c6c7003a302c1f185850736189c0048bc7182a4a5460182fd05ba2bcc9878e891d0a40fc2d1917b075a145c4c6880100a10b7617e83d902be42dc2c682dc801315cc2ac800912962f1c57988171805189e00e86c70c4e302c1f1839b14161a4433f462798160f8c2b986268ef716142b986010b3a1ffc40082d10ece0a948ad46c7801e2d3a313cbc7180230622f9c42f0051179694a8aec8b73156400444f78ae644c426b906089a7025c1cb83272096155c0b080f91c99100e04b802a87cf0b4c10643278aae249a169c05d1022) (ReplayFast.packedGroup 6 0xbfc7f8815b029208c41ac83d906160e5c1a78573039a0e8c14c8c4e874708c417f81a71fe205241a78573039a056c1ac83d906160e5c1d1829987f20bf41c788fd053200a412c8f5721de23d21d1c57307462cb462543a38ffe20047448e9122622f6c40f8bd6839b16640e6838d1bed0d3e0d382ff04620c2c1cb819d069e313c4748e890f6e39ac62f434f86160e5c0d38231033a3c441a742ff834e08c41d182ff0a5e0d64308833106160e5c1fa839907b2184417e8f890d06235c47e880905321b3c4d190ed1ead0bfe1d181a7214e08c42c283590afa0c2c1cb82c704ba270c45c8a7514be136455582e785ce412a12ec3f10ae6161412e82ff0b3e2004748913114dd09762b985850afa097402843a3834e0e8c2978f5b04610e8e0d390a7046216141858397033a0d3c2b98c4f07d205d44748df70f7e1dba1a7c573069e07845ec425d8b2644943ff85b101ce112c12e434f87d205d46fb876f05ff1374417425da17a2312118c61116fe08c43088b452262219411cc7c126d62dba118c25d034e429c3088231148a44ac4d94231834e18442b98231118614ba118c573214e0d642be861106160e5c0ce823913b62d0426e82308473160c88689e484631f2c338859305ce44cc85e82eb0051069e308830b072e069c11882ff0ae6295453a8a4115460f8c987881704722a6a17fc231034e0d3c1d1857305fe2c9c58c83e31fb10e8e308823116fd0d3e11881a706160e5c12e858505fe2ba458c83cd13221b94418817115b20e2435742ff8baa317a12ec61116fd08c60d38611046215cc12e8a4f1a760bfc1858583069e29b444e83e32006168c106852105a50d3e32d8cf50c02244454f425d8462069c308830b072e09741d142ff9472251c518425d83c210645364231834e08c412e857307e23cfc17f87ab16290bfe2b98f3f0baa316a12ec611046215cc2eb8b44846308c40d3825d03c2106456f425d86160e5c2ea897917be0fe417e838f103a44c211cc3f905fa1302118c611034e08c443188808463160c308830b072e1ed42ff41a784722ac411c861107a2069c11885731e7e31c2118cacb17063c0411886a0834f08e45918beb0c222dfc95e838b0ae60e641e8861106160e5c627817511d237dc7ba8f790ee214fc3c186710d9e1d9c85a8d4b245a43a451582ff04ba069a11cc611047217ec52783d11a760d3c5388a31252a189c535434f86160e5c1fa91310cb6216c74886011d123a140d1903722f6145c1a78a968bf708e4537830b072e18440f083a3945a29148c985831366006c4a78a4c847308e42fd83a30ae63cfc5f343a38bf608e4185839707ea0e8c1f885731fb244c41e6885b069e312a2fdc23910760c2c1cb839907a2217417e85fb034647b474886c10ae62b8c1e7870e90b315cc1e7885890bb15cc5718bd902ea23a43b78f750ee21a547c3483b83c208e21d1c9f7034507862c2913103c2409a11cc3d10c2215cc11c83a310762d1c55d8231165920ee2b985d6874708e4308830b072e160c2fd83a3168917ee1e886cb1e2908e630885730472175c5a381791681175e89888630f6a257a11cc611168a160c1d186110ae608e40a4885d25062b1211cc5930d96160c185839707ea0e641e886110bf60ce41db82ff04720d0482582ed106619c40f7801b10750e8e95e861106160e5c2b985d720fe20cc1d1479d8f3a2a7a0e6c3e30b0a05d445a837f039a0efc2a18be693274a5458549918b0a17541f18c4f13e62ba24bcc58512f217547458b0a92f3310c48a81751eea37dc338907f02cd257e5968b7a8bff1f445b78b45158a16741df85310d5620cc2ff89e489f70f8c1f48a9281ef13ec532405380a600a2058c29901ee0324058425d81fa09724a7c105209509e613c8dac84f73824665827b1c4122be2be8f65115d0b9e2c98f2884bb4144173825d129d25662e386cb0d921a0c4a7822504561942355c3e50d5524ee90e8800923f117c72c49138a8623c2488c599071a150c1f281a4920b0edc1d885ef8bde47b2250d2bd09420452478c5411549172e1e5857503e5129e09a84a702590b8608083fd05260f5c2e580db237e0b82308c30b1dbe0e5e308871f072d1ba62e085bd0dd10e5e007801d015a18441cb88f10662429c52783d10346263451d48f191e2295488b89b291e32ac465089be86630cc452748959a56326a1cbc0ad003a0e5c308800f003a02b444a871f05fa0e641e8850d0ae62cb43ff8801216a3a1446188f125222b2a478c2fd0732438c1f983d124a24574114880891872cb44008e9111012256308800f003a02b438f86a10a8615cc293488196fe44c45a246a182f22db2308c611015a007435080490b0221de1f08ef3131e48f2350c6a10d8f003c5274611803a1a840078a4b0d8e02b42868599071a18423f5d2c705a518461f685730b021674158912508861ffc0c180e713762a4c27a838f0c22413433892d28f3b4a5454946a1815a007400786a08d8f02b400e800f0d421b1c3ce8a4f07c216042b983c31de6400c3dc91a304161d9c83182d314751e763638a4f07c22f848448223137d1b1e55185730a1a16643ce46a18d4215cc7588b2c8d4315cc4fc8b6e834b2ac40d28a6e8b6b16645518a6d0ae644c443187b5071a16721cbc57313f10cce9488c5e86634a5454a416982f2)) (q (ReplayFast.packedGroup 6 0xe6c1e58edf10021d9c74884c50bbe097438880b302921b0432984fa8aff15fc85145b18aca0f2c1be8239034615cc76f871f26c2278a2b2c3cb06fa08e476f80f7216621d45b9865b0c0111162c183e50fb10df611c857301ee16142ce88011d2211141e689c10e22178c1be90b31ed616142ce87ff1d120fc40f7812305fe19c40738d8b16290df611c857303460df422283cd0e3e3dac4e8444586fa08e42b985850b3a2004748876701ee0f2c26285df016605244e087110d82194c222839b09f7219c19c44458ae608e41e58f6b06fa068c1bfc71f143d0df611c85730b0a16744008e91079a44c407b8f6b2166317a11cc23906fa068c76f80f70b3227948598b6f0b060f949878e850e321c5c338837f16ea15045bd81051e250dfe367839b09fe42cc04b863f1ae2212435989590d9208945b384450db22dea11cc37d1dbe03dc4408865216608e21bec37f0e3e03dc1cd837d0b0a15cc1e68b130aca2c6c2a08b1f257a008c27d8b0a8acb0dfc0d1837d13aa1c7c07b802b812e00aa27dcc6d1cfa167c4e0871109aa1b043298fb7045718ec31b8905045634821bfc0f706fa15cc8598b1307c63004591437d83460df41bf44a18c7e025c21f8f0486fb1c7c07b839b0b0a15cc1be84a107c64c3c7448e850b4608340738817249e45ec85c85170ce213fc7fd8c4a89831ee421c44a18e3e0c2c07b839b0796161429f81b30b3225f41f884ff07d21b3c2238c570a82316c25087710ece3a4426285df1d4e44f405981490d82194c3f344a1a06e048c4a182d2888f025c6b8861521390fa67bc905b0fd645ea1beca1f07c64c3c40b837d14350dfe2b9837f061603dc1cd83cb0366111c75b8cf510b6218c4be8e891ce20fa2223cc5f07c64c3c40b837d189d0dfe85980f6869f1a2427480e71ff60b2a0d1c34f0ae6068c571837f061603dc0d98585079e2fac26e859f0ffe20047448767127e0fa681b82d302450dfe4cf871f17bd068e1a781a306fe1c7c2c283a286ff16141bf83a3a21a2c8a1bfc0f707360b1c34888db16260d644418b0b06fa1eda16ec8831d721eda0d1c34f06fe1c7c2b990e90ece1d94744858521fa137408b82dd0596466c0d18c4e85bb0b741a7437f8ae643a43b287670b0a43f44cf80f70736045c1bf89b105950dfe744919b18860df617e8c76869f3b7c5a28edf069e1c7c1be912b15950df62b990e90eda21941a7871f1dbe22021a7cedf069e2b12011c6e500450d3e2988b6e866321d45614291a06e18d409141e38b42167426e81e284e709cc148425d9d4e270455d423f83061aba015c59900561c8a0d2c997028d03de0b480f707ae0c2c1cb829320be06920b4c0f706160e5c3c0861101ee1b9c19880fd81ee0f5c1858397052610540d2905f1a161e04373854302d203f41f28c8282d303dc185839705260f5c0d2905f0dce150c3c084150c2221d40b441a586160e5c0cec4151f9903f62b985851bee16744cd8b0881ef03f4185839704ba067411f81a501ee23c455641a581fa0674308825d149e069418583970e3e16641c682cb14de0cc41fc82fd071e261c9b5423f834a0c2c1cb871f01fa16640ce838d0c22097452783e3078615cc11f83f905fa0e3c4c542998c7e13e438482a31f6d08fe5278331147a29c440b8a96833b069418583970e3e03f429f834f047e059c0ce829904ba1a4416388ad14de2a541acd36b06fa1dcc3db423f86b215f41ec92bd0c7e13e410088af088e124c24d842d095a01a4035822b0a7208fc25086eb0de247dc328434f85320c2c1cb81a501fa14fc1bf825d0ae61c7c1a78a5686ff4af41c785c712b21b9478a82250e120ec431d86a91a410d3e5378a3b102e2a5214cc0fd034a184426140fd8c22069438f80fd0b0609742b982990b3a200474887ff1d120c2c1cb83f10bea40dc367817110621e741e18565119231b42f18a9705ff16743ff8e8910020fc40f785f5024640dc83186430c121b4428c87d71fca02a43d140fd84ba06942b9830b072e1c7c30880fd033a0a6427d823c853321d452540fd8ae603f40248a9c81fb34ec9b08a4a81ef02c47f880d90eae03f407b425d834a0c2c1cb82990a7e150c2a2825d05fe0d3c2c283e3078622d41bf83d918960b2c63383f905fa0e3c4ac80d909fe18fc7c489090e110dfe0ce8431188d0d3e2a1861106160e5c2b988ff06fe0f0c1a742ff84ba0a642a285430a7e0694185839707860e8c2c285d507c622d458d8b0b05fe2c7a1d1c6110a8623fc2b9830b072e0d3c1bfc53f10662d9c17f8b7a869f0f942c1837f1cd6243488c8cd30f6e178c3218e8517923f9a12ec29904ba06942cc8a8885ff18fc1c789591f710a6614c858505fe0f8c2b983c300a237dc7ec88011d22418c2b288c90bc636c40f786090d6a190c4ce42ff853216142b9859d10021ffc7448df704ba0c2c1cb83f103de17d481b81230d9e05c40b980e7069e3fc485e875705fe310a1a7c6cf061620c4748876717ae2c24118915b054a44f217fc3f904b231e214cc25d0c2226ba12ec71f034908c63048e911d4e1ad40e6ce91079e44f475390630f5a178c3218bb4834f1a2483f41a58462161417f81cd034e16d41f181a4834f07340d382ff04620c2c1cb819d09f609745518a750efa220a12ec30b072e08c40d381cd06b23c4412e41cd834e) (q (ReplayFast.packedGroup 6 0x2464569431187c616147448e850b461c5c36e85170b262c7a179c2d10f5a0bcc0c242b188fa100c2b282b10afe0c441f185a10f6e10745c545a187c616147448e850b463c6438c85170ce2362c5f3431188fa15942bf83c107c6161408b85a109d616c41888c188b6326941e0857507c6161416385b10f6e1ee474487670b4608340f9891b03e916c648c8bba8b4311f42b2857f078215d41f18585022e220c3db87b912fe3a243b38153029a168c10681f520c623ec31a457f80462f441e085850366008c61d80f391f603ca27dc3e309f50ac61e0857507c6161434582b10b3a0dd40b888010ece3e340f9456595c611f45918739110508ce1c1823288fb0bbc011847d09fe2b141e08b5b0b060f945a28565169e0c4677982870f6e1ee44bf87ad1d0a1e4c1888719167622822b2c4ff238e12bc3448593096f133c03c863f012e0d9435984ad026111f61778ecc888b008c5ad44038a7e0bbc20184d5088a24542c1859d0ffe2004742876708fa2dbc85c867116260f1c18080b325da253425b447d804630aa222c53f08fa11142b983bd1ed5111617787d105de111223ec53f05de11f42c283e30d1e147a201c53f00463f3427f85a110021d9c2b28403122a15fc18080b317be2eb41178d028aff008c56f84ff1bc22edc56744038a7e168440587c1077a49d417787d10805159629f80231f9a168440087670aca245457e8bcf098a02cc27f81328acb14fc177847d1d5e147e0118b0088fb1f44222440392422d121fec39523f20fe477b802886d30bc41bb8f4686774804007433189ba15d447b40ab87c21a3a030c01102ba02ac03042db9d4a063c1ca83310ad2057498a81fc830f1c5416d81870ec218c216dc3fd08fa085c0ab82db0ada33ca177c67505dd0cc6752818f0fb50bbe28f8331230e3b7c00783c705de160c1978bdf1816440487e83ef0eca135426c8e851096315a197c5830aea0f94298832f178e209c25f84e90f6e27c474284d910962f92177c51f1dbe003c1e38331230e06345058a01143e0fbc7798287127a1ee43c78a1b05de0fec89743318a3e06341988edf001e0cec1b482cb07ee165c10b81712596100c5ec82f1209e3d1c910886a8807160c88090fd21fe0e043b284d90a7e3a148278c470806313a1b4c00f078e15d46058bdf0b060fbc14391010ed61d9417782f11d0a310c38b818f07f60e5481e433b9dbe003c0c68a0b144e0cec50043318a3e15d40c683c1059616042b2800f06620f9429884d3178e2f6425f818f07f60e543db897f13e23c2c1098e850292136429f81091e32079c5f286cf1dee23b2198c565001e147c1e0818d14160f945008ef3050e0cc43db87ad031e0fec88483950f320da22b2c51f004615942988bd109a6482c5ec4565831a008c50a84d32416286a28fc18d15c6275428f918716260f9421c87b71d0a1734338907f163613644d5451f8b06008c5808b1f0a3e2c4c1fb8edf15e6165c9658217161605c417886d906ba091c569451f963e160c571802316020f94269843916161edc0c783951d0a1e6478c85cd0d9e19c41b7824524162bcc84c82870c962c8a27dc51f1015134e82784839cf22302223c3771d0d100e31f880686774b2c198ca1b1d2a210a11cc985256907565ef8985188500ae76f800e804715cc19881d500560c2c07b839b004602b400780090472160418580f70b3a202c3e08ef30f663fcc56142398a8214fc11c8b6f16ea0f8479089890c7e22aa198c1d500560c2c011800f00121c7c11ccb7f1102196c33c83ef079a1a720eac02b0616008c0078b44805703dc7f9857303aa0c2c0118009015a160411c833b080600ac43b8b1280570c2c01180ad0a82002407b81b3079e0cc407b802b18ad100e2c083cd0717180432e82fe867708e40ea830b00460024056833b07da16041c59227088e3a249878b12871721dc50f433b8886100c3d989d086633bcc3c483308473075411c871f0616008c00483ed07162c8c19d8ad284731c7c1858023015a08e42a0853f03aa03dc1cd800907a20fb42c080f71326111c2698c6b0b1a28aa11cc71f0616008c05685810b3a200400483ed0562060c11c81d583aa0c2c011800907da03dc1cd80ad0b0215fc24185410b620f0c29f81b30b322f9427d8ae3127e15941f445b183aa15fc5ef448383aa15fc185802300120fb407b839b015a16042ce848310021ffc17e8adf067b0cf44c6457f87162b8a0eac30b0046075405644fb97be28044cf8ae2888f2e64913437d90b6218c7448e7106f90cc62b983e30b0a4c3c1988e2c86fb082c198ce89041a360c16942399d2244c4627422ba52a310a011c0231fe603da110c3bf1ed5075694a8bd8834710fc37041558aea267c1f181d504420b42079c99f0aea0f8c2c2843912fe1edc3dc8e890ece168c10684c500ba04e405e80b702aa03cc3a2875480473b7c11c8b4504722b8c27d8585047215cc18580f7036616641e7837d08020f8c198853f034624fc1f486cf0736111c5f2854117ce008c95e8bd91cfa1c3c38886c10ca608ac38444fb847213ec20c8bea8acb1b3c22344fb84720df61be80f68347068c11c8a0086fb42cc5ef433187c60f3c2c2859d266a0ac4400876720c60b4a11ccedf01ee08e41be84fb21660cc227dc37d047215cc2b285b109f615fc02844fb81ee) (ReplayFast.packedGroup 6 0x940038bde804b00941778095000e160c0758a1f046a15cc2cf84d9045710c462b4025812a0b2c012800701d6008c1778095143e08d42c18b6f0afa16642b9822b0b3e16741ca84e909b2315c21582430562216c28d86c11ae209443678c551815094631f83951ae20a8c14d9195045108d650f86910b061ffc4008e891d0a2dbc11a8123206e45ec85c80e701d219c430486470ae61ebc28c8f13059503ae07580070b06443462f40eb85de001c2c1809513c6008c50883c51442409c00d91310cb6135450e885b0c0218bc7448e8507cd012620c8bd4800f0bbc003804901d62d120aac63f1f6d03ae2c283c3201a0f8c20487b71b06106c1284049800e02545004007855205540d9804907c6422432e83bf11061edc6c1840f0b0a4434744820d01d6168c742900d1e3217341ac86b5000d012615488830f6e3a242d1898f0091055604a857305520f8c1df8c0102aa28aa154c2a905de0b3c2c1910d106e2dfc26c82dd88622dd2167c2cf055202541778599059626ac26c857316ea134c790916116ce1b3c3608e7a859f0bbc22242a9812a0bbc4f2425d87ca32e20fac7150e8e2cc40ab8028812b0094029d155076225840ab871501b213ac84a830f11da0bda012c2ef00a6009404a8b6f01ce008c2e8857500460fc409187711d121d9c748915318562f7c9668ea10e210256589802584ba02540fa858500a6039c1f1820d1d121edc196899f004a008c4fe838313d109760fa858500a6039c1f1820d1d124c3a0fac2ef168a009404a857505de07d43dc876721d227920fac2ef004a025402980e7004607d41f289190aea39cc4ec41f5878215d44ef80bb21d210e468a840d0ed20e9c3cb82a904ea2cba012c09500a600942c280e707c608341e083e32411009601282ef1689009602982ef01ce02540fa8025039b09743dc8ef3169d00961f283c1003a160c1438ef312fe00943db87b90cfa3a143cc87ad1e320b3c1a686b90276073212ec7671cda3a441e0857524420f941bb825c83eb0414029409580a6039c011842d0b0a0f8c1068e890f6e245c1de840880a702540298bde81e721ac3b8880103ce1672029c2ef012a07d42c184e901e615d40298b6f05ba43a487f87650ece3a24742863d07cf079c16542dd80a6025450f41f5812a2f7c079809500a607d42c28a1f0702317a0fac0f3012a0bbc0298b732326278a079c2ef012a2b0c011805313a203cc0fa8e9f15dd07d62748adf15fa1a249768acf09724c42079c2ef012a2b0c2c28adf00a627448868b18812b025407982ef0a62267c5a240f385ba025402980f3078215d40aac3e31ed610243db8e891d0a1c4c2d18f190b26145c51340f380a6025416e802301e627f45018585078223ec1f1857512fe10240a9814d0f6e1ee4148882a81e706cc01180f307c616141e085751ed625fc204815503e903ce2c283c101e6285a16ec09500a60bbc1f389da812b10b42c2841f0046025456e88c7077a403420d40958ae610b402980950b0a0efc1f18f0b11061edc74485a31d0a3c6416e847c812b10b420f8023012a2ba456e88c71942106a04ac053083e10b42b988830f6e3a242d18e85077e0f8c2c290411e16205426a84d9163a025478c447d8a2e0b2a216c2ef1589107e02989d4812b145c04a44038aea24821f3c3e50046277c1e0857513b225fc8b0838306ef0c54783400581de001214cc5850aea16742938298862300cc0a6829110b50a663ff8e89206e20043b385750796172c26280bd02720a4674483f11b060a42145c3bd11f509b61e0826c85130b1c20d426d8d5e145c48541f58f6e1ee40a9814d1d121d9c2d1820d1b52418c31a4053880607d4029828905162c4c5ef802318560a64605826d18b60fb427f85930e26237c31e426d8046150462b863f012e0d947828f5f175a1d64136839504550a6614c8d3318b50a66058854118ae18fc04b8365222608ac21683fd072a1b7c366829885e730a43178c2c851707d40298403004630ac5ef8bad1bc208bc6f2428985de2dba029c05303ea245417782891626317c5ef932917be0bbc5b7858505e6316c0118c2b060202cc14542f398be412c00d8c56851713ac2a0898318ad0a2608b8b6f12fa2c4c62f82671815014e0fa891508060bbc01180b105122dbc6158b1318be13ac1f8828b18ae025c8258c5b04560e5499680530eca0ac67448e8503cf1ca481b405386022e4c059814903ce064c0c480528517150426b8c5b1f962132144c2c703ea245408b82ef00460a245b785850b3a1ffc4008e890ece30ac4be8bdf06022e4c05e814d05210a2658981f588fa0ac41888575078207d41288f6b17160e0c8d685a10f6d09460118bd083eb0c44179828b051205560aa83c10aea0f8c2c28ef304a21edc4bf81f51d123a146c18153029a02dc2d1820d0e2e145c078875d1f5d0a26145828907c64c3c27f83e30b0a3a2474285a30e321c5c28b86711ff630520aac93d02a90a2616383c10d220f8c2c2811703664b7c98787171d12168c1068517051105561e088c102aa1eda17ac383193d0bce18885750366008c4b282f307ce0072179c57507c6205c987841f18450a2e1f185850d1d08fe1bb823e85133a1402e87190e2e182414487ad05e60b4417a875e85130a24145874886232b8c2b984fb0a3e16142ce83110f6e)))) (q (q (ReplayFast.packedGroup 6 0x142cf8c5f09ae315a002c3cf0b0a1ffc4008e890ece302c941915b07da00cc6c1820b000a083217cc3cf07e21ffc4008e891d0a360c3b38e91024640dc8bd90b918164a0c8ad8ea7227a03bc07881390d6a182433d80330bc61cca146ce850fe60ac485c8c630cf2303202ece891d0a41b40918cc12171000e1f483e3024e0f042c2857503e6045c80185a3041a01744bf840902721edc3dc8d830ece34c445f8da9000618d213fc377069108de1f185750a821bfc11b82f8804b3dac012821a80b3488418a831f0f1e09fc141828d00b2092c49b43e9800e0ab400380d316de13ac00380d3024e001c5a783fd1de61ee41f48b5a87fb0f84003812706163bcc84487b90ca64bcc804901487d30e6c29643cb8ce243821cbc3c710023a6c405437780220bda1a0c3cf07d1049e0038811024d0bb63358cb304f2036c80b4127800e0bb41e9834116460bb400383d3024e0d0647c80d703f62b5409681570623031c477430f81ba0e9a093c00705da049c185839d07a641e418783110ae60f2433c88e10ca6036c80343118ae61f4c06d88d9200e41bc435430f861e2bca093c00705da099c585830f024e001c17683d3073a104c1da83b3018e036c275815f05820aec09b81330032194c93680e71ba602b45c283370ee21b043854127800e049c562430f800e1e7c17642f78a0e1162176c0071cee2c4c20c8b22855b036c2758ee0855713ac17b429989fe1892108d20104210a5629f84ca84f33c8c6f0427387aa1d4a0e7c0ff039d099e1e987e883f300745fe41f3853e001a07ec1b301f907ae1858396815b0c2c056400986160022063c0c70529030e2c58a5e80273e6400940c18186000c06041279352003a052d131081a0a62023c3cb0ece3a4426284290e21001e023871f000d011e02382ef168a0294500858500462f440038beb09ba15cc24a859f07923f7c3ff8801100a19543a7839d03d62b8c1ea8ed701662e2c8f98127010209e42728be483d72f4474883c90e1e1d9c500893f22b607cc05c80b5029a0c5474483f1024609cc3d640a5800e1c7c00390a7008e2b8c052853f000e0e740238beb05de2d142c2802317a20f242b983f10a4221642c6915b17ca02cc27584d71a060c646d640a5800e0e7402382ef168a15cc5f581170b0a24fc133859d014a2f1c3ff924f17b106c60d88f3a8327443461d4047800e1c7c0fc82ab000e07ac2c183d5073a011c2b9910d134a0a6c2be87151dae033426c81ff18d6055c2af895511da105c16581e9252a064c62742ab800e1c7c00381eb05de008c5ad81f907aa2dfc26e86a3166a18ac1178b7523e60c420fcc2ef000e07ac2c180470046279450a857306ee0fc41e283d50cb644c42f288e110b6218450586711d0a1e5c1fa871713ea1b3c11782ad055602cc1428ed503f62cc42b4815702ba0d041fe82ec83d7011c00382ef03f207ac38f8585074644041c090ff061e1d9415887f318e107ae38f81ea83f327940fc83778e3e28aa1b2c58510b6218c7448e850f6a1f3a0fcc5850ae6006c8988a2310b6218c3da859d056207e2188c4e51b090c3e1c084a521f907ae56281eb16fd082638a8ed7019a25520fcc7f3059507ae2c1838083c3410c7fe81ea808f001c38f804682db025c2958926808f001c853816d008e07841e28007022e008c1ce834d0ae607e41048c4f177608bc1bc8d7f00623ff481d914e84130f1432d913110b21794188900a83f32c8c2f2865b15e6238479d867103630ec41b2416d808e07841e2800705de2dfc440885b1d0a0d345b388d905e20fac5a787ad06ee1732023c1f903c20f14187800705de008c02385730b0a14fc104816d18ce006c638416d8a82103c63540478a7e0e7458f8b230a8244c458d885b012e06c452e8e8903d205c40c4816d008e3b040738db88413025c2c2839d036229740f4814902e206240b6804703e61d943b38e89100208242cf80e71d3107e6177830f1102216c7428b7f000e0e7429f802316f61504948904f16ea2d3c5b3809714ba0fd40f487a7031207e475f41e185de008c5ad841f03c230ea20fc02305de0c3c5ad8c371876103e898840d8562216a187c0070e3e0c3a1f3c58512761672187c007214e0c3a1a6c559073a39bc0cb86e507e645140498ef71df50c3e1a6858507ce0c3c2ac8007073a15cc20f8525081a103c569440d8046103220fc5850ae6001c1fa8f3b07624b948b7440f8b3a17e46d7440d845e37bc81d8d86869b0c3c00382ef073a0c9c1a643e7861e001c1ce857300460f9c1e6840d129600742f28b070ef6309a206c5850ab20e741fa8f3b075e44bc2ce88870ffd0f9e18782ef00462d842c184f7064e2d621d3c39d253d0dde338828506cb0414828430f800e429c18743598cf21e42187c0070e3e0c3c1ac83c50b0a15cc2ce88011d2244c4387871118e21b1417f4359861e16142b980230b3a2004748913118750c3e1ac8007073a15cc17780230b060c3c5ba8a5d0abe025c0f4818902da011c44088630f6a166c26a8136861f0bbc1874359800e0bbc01181b1069b2dd4187cb7f0b0613da0d8c39d14ba157c04b87a703d204f40d842cf812e18fc1b242a987e2449428b905a85371614886873d14bd0976927885a84a30e0c59a42358b060972075c44b0a6502561df8ef31ed6009615887b6800f) (ReplayFast.packedGroup 6 0x1a3c39787b90da21b5428790e1221e19ec0be41e787de05a42be81e7059615cc01e8009086208344198c7a83cf15cc01e81690012293c596880b0f823bcc38f8b6e8303079c4e8417d9d221d9c1e7915b1d4e44f4831824a81e71614079403d801200f411b817d15e6267c38f8c0a82fb08dc01e85730b0a00241f684110e7a1ddc26c8871047a05f41658be10e3e060211ec57308861cf426c853f000e1b9c38f823c849702d42f1874c847b2f8494a80ed20b61b3c20887711d222c4c6218c571d4e18fc1ca8846846f282c01e85730012275411b81eb137e285427490e51666250c513423793aa22140d980070dce4a5450d83950e3e287c0128237230623241a08a230d8241a201ec0090d2200f41f8823d0ae605a453e89511fb24d041658bc70862030c26c8c10847b002401e83f10afa1614208877710e21c64338816902fa0b2c106c59326122112100d07f154906064808c5682fb15cc5f089f90e3e2a7201ec00902d20fc49a0803d144e0fc42b9823d01df10c4044403d800e15cc7ec89be801300245bf803d001215cc4a98b4e81830f944b940ad877a12fa01ec9e5001300f400480ad018203bc07b84110eee21c43b8929500460f5c6278be1131a0ccc8918b2281df28ac060c03d0012376c011829f015a002407b8585213219e443588711eea1ddc0b88181024603bc44285730a4e106445f853f143e1cb44ea403d81823064060803d02fa1b9c16584dd0b0a15cc2cf88010ece08340f88585003a0fc42b9897318160f542be84dd109a19c46f680e70b260bac8998200841b001c00e8b330702299a0bec03d09ba030400e85850ae60f247ef859f0cb21ffc15882fe818315cc01e873d09aa110c208877710e242e433d867d01da416c65087711d220fb42c280c10f0605f44258c7082fb150c55840c183e6001c37386d1187626941e482ec807b282c50a803d0ae628ac2c283ed213221c43bb820d04c6149c26a853f01ce1b9c0038a2712ee022201ec001145500961e48573004900062b98f3f07920fb42c290990cf21794131852710d621b44388e851eea238426b85170a2a14447489063030205f415486590caa1a643d8870f01de127c3d186c3117e1cfc3a187310f921f5c06084230c260b24125878f00020c54189803c85db1c3c38886c518fa4342172c5850006045c1f088a5152215cc60090891a62194c8968a3485c31604537910d15610b4e8868bde802f005c00341699cee001a0a0c14102d50576111885282af1b9c00340cb82d226e200bc2d302ae1d2c0ae801701950b4e47185c507660f6c0fd869303fd05762cb815d02ae1d2c17285da8403105c1004061a20e234c0c8806084073db48218202855b1d9c180428d9cee27fa13fcf6d208607f2136c1051a65090e1d786208463091c6ec420b8d1212bc082832283ef13d425781050d1212da0f3c38507c20d2a0b6c00302be003c0b681e722c62a1a0f3c00302be003c0b68011039b1064548416d85c2008a0afd1470006458c093ca9d113619c400190e114750046008812702be15cc07e8f3f16b5057e19d8127879200442b985430b0216744008e910e22194c8968573002243940938f3f1589049e8b185730022150c2c0859d10161f04872811f98a62c4a008c71f000603dc0088a8700b2000c07b8011150e0f9451a85750782047c0af8a47252a2a141768127261e29a20afc003002203dc54383e5146a047c1e0858105da29a49878e851fce1c648278671053a0a143d6821b12fe04ec11887b8823f000c07b8011146a15d454386c71e46047a008c003153a016400841018ae616041c5405987ca1782008c01100b216041f2809502020e5c96f805103ce4bec1364101858e000c448841a812b000c5274059800615cc0088059020229f404a8a6e8203000c51681cd1489016600180f71e45011e8708a328023451c00180f709fe143402c81010b563eec09a813308f615a40b8803f01b6004410582430aea011c43587b90436227a055c00314f901660af827f0006016453d929702d901660af827f0d221604001811707ca134c65e85750806016477980ab0f6e1ee42a08e8503ee137c78c8719016e1f7c287867b0f42443a02cc50d00064a5c02c427f800629b42698cc282bf13fc0af420b94720da451b416d95263a5444f415f81b632ea093c2b1249e0dd411a411f81ee007404a8a6880b329fc53d84d314f100465388a6d06d229aa001c007024e000c1e9839d08260ecc1da83dd01b60aec16080110b0a0164936811f09aa04cc07392150419047e2758d9e80b3049c008800700060f4c1ce8413076a036c16083dd0aea129c09b80e7023d0046003800307a60e7420983b501b60b0432980910e3e1dd483c812700222de45a685831f664262008c00700060f4c1ce8413076a036c160865305761c7c3ba907904ce049c89e885b1d0a004426a84d7026e2db4049904f015a41ca008c127000e000c1e9839d08260ed406d82c10ca61dd489e88630f6a0aec2ba815f002241cc0568581075500161ce855f09e205b475f4003800e0ab400183e9024e001c0638811000a09fc2c2857503660fc41e782f90b3e167414687650f0a216c6058c5f25063a9c89e90990cf2195434c886b1eea316c4be8bad055201641694005800e204400183e90b0a049c2ba81f3022e)) (q (ReplayFast.packedGroup 6 0x160c06040b980123062051c059001200040238a0d08322822023c00f0006226c53d8671008d02260048157136d01660048001002e2a0c3bc80090002005c8a389b709ba20dc53d400981121c7c000800901121de402c800f014615cc2c181e30a861f841f789530b3e2c8c6358c7109aa215c59940a3800200240448779001e1ffc4008e850ece23645998b228113002402c81170112000400780a30ae60f2405687e1165a0b2c373822b065e10c458d40ad900202e440540a3801206cc02c811701120fbc2c18001001e028c0f18543015a0b2c37384e52216212c43588730f82314c0ea40a38ffe20044058e850ece1f0446c8b3318a62c62044c009011201643f0811707de000400780a30ae62cb416580d10ce2173443987c118a608aa068c4e90b2e3ed422580aa8147002402c81170366000400780a30a860b2c44980ad8b06059c14587828147160c02880898b060fbc3ff8e850e3219c4000859700b2045c04490eb021e02ac05182ca815712c42be9133089215bc20b85051059028e2c183ef0ffe3a1438c86710002165c25890eb021e003c2b984e910023a4428683c90e22194c3fd86b281131ffc7428001001e002440587c118a6028a02cc00903660fbc2c18001001e016427480ab0ef2458c2b980ad144e275459987650ece3a1440087190b3a19c49268088815b000400480ab0ef2458c00790e513a902ae00483ef0002003c05680ab113619c42e6886b10e602e63b387c11666047a055c0ad00b200240d983ef0b06000400780b9059602ac2778088817343942a18180815b016400481b307de160c000800f228e02b416580ef015502b60008009001e160c1f791470a8602ae50f85730cc901660048001001e01643bc916313aa2ccc3b28e8511b228aa02cc00907de000400780590aea2ccc6ce87651d0a028e46c8c5e80b30164000800907de160c00780a3113619c42e688730f82047a051c9d10516275a02cc5830002003c8a38a2b0516287a004c0090e3e0162004c0ab0146002451d857514ed02ae0008059259625a4051800f073a1c7c2b98953189e48945dd40a380b200048b189bf00b200048b192cb000201644b4800f073a286c91289f480b300241f785830002003c02c80a301560ef447d80ad0f6e3a1438c8671106e13642b9811707de28ec1008e7302fa0b2a055ca9d0147016408b800907de160c000800f03e6001c373857312a6028c05691611d7a3c843db86c30d8a1b54742817d0e3219ec7c8882511b62032051c00900b215cc4a98001001e045c00386e7079207cc1f7858318be2c4c4be80ab0b3e028c435886f1d0a1d9c748879b259a456c941870f0e221e3c05c80b50236053436186c5051e197c412880d0e4a19f40c540a38b2e1c6438b904f0ce21b3c62184b10eb2028a055c3c907de1ffc4008e851d221c6438b870f0e2219f433d86d10d8a21a2051c18f0c6501660048001001e01640938009137e016601e8003000e1b9c000800f09a6160c1e488fb0ae6165c1f78a2b110a275450d90e125be0e5c1fd818f072a19c433e867b0e2e167c37f88dd096238c436884df144611043ef85d9022900f60018a1e801300043bc803d022e0fbc2c18001001e005c2b983c900b20b2c54e84bf00121edc26a84d91d0a212c55240598002003c01e857312a60f2400b83ef0b062ac454e84e9097e1edc43a8ebd1d0a244c3298ab2807b000400b9147137d00762ba8d9c80130f844c0400180022d3c00e80010012000c0f5803d16b615cc2c18ac50c9e092c3b2876716f63a1440088d90b3a130c5bf403d96b6429c2b983ef02ba2dba00ec001012a0022000c009000213ac2b983f101563f6400e83c9182a18f43b38e9120ae1c441118af28003002400181eb00b2000427585850ae63cfc01e80a3186e164c38987ff1e5a1672051c1ed0006028c27585850ae63cfc2ea83cf07da166459981510ece34741f3863d02ea06fc1c68c4b072634ba01ec5731e7e00f431e876720ae4a0c61d86790a4e06e47ba4001800607ac0008a8b002213ac1f68003155a18f42c98713259a10c4982829914dd000600181eb151615cc001800115622ab433c82630a4e179420c8f7509ae14fc5378a9d02e2080406d83d309750166004800303d601640f380d10ae63cfc2c28b1f0b2610c43898b1b0ffe290a068c4ff0ae60fb4853912d2682194c06881af0e22460c61540d18ae63cfc1e488530e22034462d41e78012016400181eb046e2c042b98f3f214e079c1e18c2a846f0f242b98f3f03ce2c8c58f867904c6149c7ba84d70a7e05c40ba8b1b210a2c2a02cc00303d608f40088237000607ac51a90a700b22a1a11bc003079208da11ec23d000628d417290a7150d08f600183c9000208de51d81e789d615cc853912d0ca61c4474891830c7a316a000c003022e0004558403d986e2ccc3b28e85217631c2004c009007a2d3a004c03d0012079c11b823d08022b1415486e7117a27942c18b450c0e0b72154c03d046e07ac0f38ac50497293c8728b5a847b08dc0f581e7007a002434882a90b060fbc164823d0dce0b2c261824a847b0fbc2b9823d1ce605f2164c9b313be379c4f142a983ce00f4562424b8aea43fc3ec8b42847b292c8728b56846f079c01e8009000e1b9c0f9869113ca1c7c5628b6f02fb0fbc2c08ef31e42) (q (ReplayFast.packedGroup 6 0x200401b8049078e3a4400086011d4e178c17f80aba4162dba01bc583001e15cc01b804701561b9c589808b81162752055c00f0ae600dc02385830b3a1ffc744800114762c4c4ea887f07921804562865300b2022e571871f074501661fc829307a61fbc1dc80e1019e0c0c0838271005100de2b98059077a08d41c1803680b3001c007800107222c4a028c3d3133645b2024c6e70012003c2ba859d10021d9c5998b931c7a43fc5374047877a003c11a8385145d00de0078ad2803b00041c88006801f00dc00e800f01fa000402385430a8a30dc4a78c32808f00dc853800f01fa007473b81af0ae64d8401b90a7003a003c07e8c2a806f0164007801d01fa2d6c000800f008e15cc79f8036808f007400780fd008e39dc02880490b06064a023c051008e003c07e801d00a2160c5b0910d1cee2cfa023c573003a003c07e8f3f0dce0b2c0458c3b0b0615cc26e859f008e1ffa045cc3113c22f3a028c00f01fa007450a40258d1a183200ec00100a24804028801d004a0ef40078385036615cc2c183e519a608d4338883309f218fc9a3911880a308740124037802e0b2a00ec025001e0e141de911f07c61ee4831801c804b009438f8036802f1a2400b4037804a429c2c1800f006e01442a1852f0dce09cc0458b7f221a2d12045c0ab006e0094853800f00a2150c373852f0a8a06cc0458783189e41fc0ba8f7c81570094853800f00a2150c373852f006e0f542be80fd040615141c9808b17d63b8c5dd408b8ae6160c26e910d0b3e068c5f240518792003c2b98037004a160c000859d0c0220043298e9115a21c3c36286c300a214bc13988810b0616743ff8e851d120fc40919037217245ec6c180e902e61824321850280a30144000800f004a0f24300865315a2160c2b9859d10061d8c01b857d1a32313c7e1910d0292255c5c34051879215cc2c1859d10023a4400080250c02194c568805081130e4c2b985830b3a493c3ff405187260f242b9870f0d82003c1ea800107ea15f407e81b31f861f0c8f988e70dde072a023c593107100de01290a7001e00dc2a1852f0dce09cc2b98a2b140227941b29130806f00948538001079228ac30086530cb62b445004025801e009401b8047009b045c2a182cb0366295a023c0250002342c01b83c900022f7c023920116dd011e2b9811700020fc4080834f224900de0128037143e003c00081b30b3209b41c6403787921804329912d143d00960078583004a045c01b85430dce0b4c62f40378b060f243008653004a045c00780fd0366000462f910d17be1b9c1ed829301c649441618d19188601341fc813e804b003c0128a1f036600042cc8089071900961e486010ca644b41e486011442196c146400f82d203dc54580ab02d2011c08b8001006e03bc2b98d0b00a2135401282cb0d123fec2c9800e80a3160c2cf89211016203c5354037815605a4023811700020cfc0778573006e009416586e500a24804527405189b215cc1de858300020b1c4d089250e1e01446d586c30a961fb404586db0b6e106a012c0ab000200949008169149d009601280ef81561c7c0b48a9c815705a40558419156102e607b81cc8157011c0b48e770afa045c00080ab09aa137426c8aab08560b8417382ca8157011c0b485831cee02ac08b80b9117229d42b9829b14aa09cc17082ca8173011c0b485831cee443453740ab9546443453640a39dbe291a02ccedf0001011e000804700060164051857d01b23b7c2758f591a1e2942051c0a300b2011c00180f7000215cc20c857d01b244b4275810521ba194c055826d0d12082c240813081572a4455a83bd1a0a362a051c047214e000c54e4089929e059a02cc047000605b452780470afa000c8538573153a411c1f88a6f04420ac4987404782d226fa00ec2890001005e2c98f13001f04440554009800e000c3734001801200040078059002e011c0d98089003a458c165819f0b06028c59987671002094c2ce40a3802e0024579401d8112011c00b80090002003c0cf801d22162e846058d9d15e502260238017021d011e00480010146011c8b186e705de29f2023c0170012000402381170dce046a023c0170012000402380888147016408f871f002e160402c80010012003c5798c0b07ca134c96f8c031fce01960c783950d9e08441b74017800201943bc8059002e451c004800f0ae6302c1de8385046a150c41f87a880cb000400b811e80b300042c18059017203bc8b180a300120004007819f021e1b9c03288010ece2ccc0f84065801201942cf40a3800203bc8b180a2803b303457a83e5003903be05c8009024e03bc60c4127817200240cf80590b0600040078127113619c41e48d811815049e50493011395043e0048001001e439457940b98172000402c8779228e043c16588930012049c3f08c10824f0024000800f10161f046298c0a821f000402c87790b06002400785430ae6302c1f28664817300048a380a38012282a02cc5830002002402c80a322c6043c09380b90dcd049e1778a6715060e0451940b980b200240cf80a3021e160c00080b909ba167c3ff8e85209e047c9658c02823f002453e410f8002458c1fb85970012003c4db8089259627ac10b8a0706f22aa2051c059021e028a08dc2ef14ce28cc2988a7a821f02e4077c009033e00040078c0b0183) (ReplayFast.packedGroup 6 0x8c07b80012166003c00380110d2215cc004829f07ae0c2c94a80f30e6a1cbc58440118006008c3c08000800f00040ce8003803a1c7c0038001000604ac003801d0022006c61b400380020074003801b000600d4008826d16ba2a342ea8c2c803b001c00e9163006a0f3c015801d000e006c44d86710d5630aa00ec01b16b600dc00e80350036000416b8c3b006a0f3c2ba8007022e006c00082c710b214840a7814b22b60a4442d913117a100de2c1801d006a15d40038003003600045488a4707e20f3c16b837d226229a200ec01b005600745b0841916ad00ae00d8007000600da00ec0350aea001c001801b000217541f88f3f185a253c0b38124800f000400e9201008e01242c1803d0c0e00ac2008007009a22f400e801b000201440d38b5880a3011c2c18049007a43f426a91010ece00ac2008007009a18f445e403d807a006c5e8404d8092160c02680470aea00f400e801b1e7e150c87f8050809b001c00d8a8a809300f400e80010d22006c00782c7119e2b7402680c30091013600d800f009a2c0c4e6801d00021364344907f15fd013600d800f003a001c51a857300023cfc024d201157d00f601580070036012401e8a8a8093003c00d802b003a00042b986e7000e28d479f81790cd62afc02c8afa8057001c00e801b0b0600d4024802b009a01bc00d8001179e43fc8808607240213a42a1876505e62d5a015c035000e00aa024c035079e15d4003801b0dce022402483e5012a150c78086ab1b6218043ff88010c861b543688d831d222d447534095933e006c051800081131b9c01a80070036032c508854306421cda037c99f0a62014619d8b3e809b2a1c2988a68800f0004003879f003a1a4400481f300361cbc024c01b1855011e00d8a14807b1b9c2a180488057006c0658a110baa00ac4ef401d803600042c18573006a285461d801d032613740378bd0806f02e454340358036003c580401d942a30ac1988c3a803700d4000801b006e00741368011000616645568de714b1006e01b801b16661d9c400801d0aea00d40018001007a160c2cf84d5129e18f40958832807b2ccc2a183c70aea000c2cc8c711bce14841c6916316f5006e01b8035000600045588583007a2ab42758105129e3fec552867109ae006c870847f14de011c54e403d806a000c01b8117003a00040448a4f014a106454e82d714dd00de00e8035007a1514001800f000200dc06740478ca6022a01ec0350006025201ac01d006a00f40288047059602ac02386e70b0600040608de70e3e0132060ca6f0c0e1a2410040ab803a00d401e8051008e0b2c37385750b0600040a18b330ece20042cf84d509ba18f43c190f716fd011e2868543015603042cc804714b103062868599122618fc38f921907960e32055c58301c2150c28685750b0600042cc8ab1066213741c6806f9fa2167a028c03d003a00d402886e700de26fc6f3837e80df26fc599876d10ca44f4500865b145501462a189be807b160c01a801d001e00f402886e7059601bc21880950a8a2c6a04ac00f147501be00783a315c501460078094807b003c4ea4035800e00f41ce8034807b00740608575001216040008007052600f4335805107ca438496f83970e2e19c42cf86cf1c6213544cc8fed0c6e18ec37b806f24ca04541d682bf0876208a028c01d000e19ac0008009033218fc077403d807a0024000805109a6267c1988c4f24162dfa028c575001216040008c5f00a213742cf87ff056202aa01ec0090a82001c000803d07a641e416b89e4807b15d40048581000e00f41f290e1072e19c42cf84d5083228ac7f6863f1445030600e80090a82001c00780010ae62c6c4ea80c116260f4c38f907916462cac56240c1801e00040608b230c7e19ac077c4f91f6d03862a18a6f15620e044df40cf963e02562a18a3a8113150c0b640518012310c01e8c5f07d61b6426e811c808f26fc2988a6e806f253c58d401d8002007402380510b0600dc2ba83c70b3a1ffc4008767166602241f582f103de1eb43388285053a0252044c00302be292201bc58300a2011c00e800f000200dc04480cf02f203840958573079218042ce86531002022c748871f099903860078ab8819f003c8b18ac080a3011c00e8573022e033c070800f1bee3cfc0288b0c81c3045c06783f10b0a000c0078001146e15cc2ce81ef224a0f243ff8c6d0ce2039c1688a39050a4142067c58500020b1c2ba83c707ce16740a9814d0ffe200414882ac808f007408b8001058e160c0238575078e16743ff88010ece2ccc1808b9302a6053414880cf22c60252067c001058e045c2ba83c70ffe20043b383011726054c0a682911666000c0af835f1495011e00e8037008e458c056c00f1589022e06d87ee8113000c007815f1459011e0008089006f160c00e80030ae6011c01b859c80a30fc409240498002014437340359f56000200ec0010ae600742c1859d0ffe20044058e850ece1f0404583c700922ccc180904f01662a5400386012442194c01a87ef1885022e00785730b06167440587c10ffe3a1400e8b0b1182413c00486e7011600de00780ad1471007600785730002160c2ce880110161d9c3e08037078e2ccc1808b930166007471e860124424664329803514de1fbc54e401d8ae6160c2ce8037003a0d7c2b985830b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x24b2139d163111d09c608190aa84c7057c1c1810684a719e485d8f7518ca2394435424b8482117467d4241847a08fc239845b19d908fe23b8475123d08f66748ddf08f2118c72941fb8a9e10d20adcf8506dd04be11e8bbf1fea337a06bcd6907ae035c0fd815b062204bc1eb80c7208e07ec3ab806d0f99070e640823f036a070c6a9423f995a06e4647423d977e08f4235845319d908f6672845f1c9105ae283816a84731c8455140e587a2039211bc6f7124508d6204838f05fa1edc19e87b8844700bc38e8bea84434a647658264838f464c067418d803a003a0c5ce93227906262de9142830f109c64781c11a4905f60be8895038e071463f417d992635cc0e18d2682c3010401f843c81230e6c026401b817e091c0ce4013818e036c04880a5011a024c2f981610b82173c183817d0036037486288a90025006e06380a50be6058428480db01220a6400d817d0ade023418381870b9e172402984eb089e3d3402683d31e86104a0bec5c1012615a40c441618122058405280930122036c2de817d031310d486e418783ae269a0bec0c709d60294049856b02fa036c00d85bd0482014c02683d305760e7441a417d889214f430d8f4482c313ac33680db044212d200dc0db09d604dc06380db215603fc08284eb02c20f5c029818d012e024c2f988110446265c03b8653211a12cc2b58571268a062416283370d8205f404a801b006905f60c58187018205f41e78ce080370f3c00d4161818e05840ac85f3062204c2115c3c3210d088e27580db096a3afc110c085171104fe0468efc817304fc2ae80b8843b0ed49378e8e80030004989405f8002017a10bc0011d6508460008d10841b00048f242038002480a100c001238507d60008c5083e7000452941f1800225120f7c00114e507b60008bca83d700045a941e780022a020f1c0010a910756000854c839b000427141cb8002151a0d7c00118dd069e0008c0683470004587419f800230920cec001188906660008b7c83270004557418f80022fb20c5c0011701061e0008b2483030004630417d800231d20bcc001159105ce0008b6a82df00045af416d80022dc20b4c0011541059e0008bd282bf0004547415d800230e20abc0011879050e0008c2e827f0004620412b80022a62093c001156d04960008a3e823f00045ee411d80022d2208dc00117c5043e000892a820f0004531410180022ef207ec001174503de0008b9a81e700045c740f180022ce2077c001175103b60008bb081c3000458b40d380022c12067c00115ad032e0008bc08187000427040c18002306a05fc001181d02e600085a9188102b61f288a28157013c55340a98002305a053c00118e5029606d896a809b00040268c5c80bb00040268c611dbe000460780d300024a5c6228c2f04722f8a02bc57707860cb402b89390ea21edc3dc86c30d8a19543cc8d830ece4a0c0a68153062a1eb405380bf0e821c94393880d01e219dc0c5404d8002013486783c3031a01745828c3d16be161c67a802311f62f4c0fc8eef0f6e32d202ec001219e01340c683e50786029402e857725be300405481050156162c85c87170ce202b40b783ad23ca1af2056c00117ba1b645f640ab80022e042698b6a815300041f280a30b1623ec38b8c1b0db2301a052c00107ca0f0c1ca80a5164a2b242c388fb15ee04144da924f07061edc174843915cd02961ca83e5078615dc96f8c01014a04141fc80a9000226d41c182e9171d02a60008b811692161c38c867102dd0296051858b00020f0c47d8c16814700045c0929116a501760008b251592422c587404d8002433c0c683e501462c1461e8c4116be13fc4088bd3004601349878395058e0172051c001219e31cc867809507ca000486792df18de2ee4827881104f231345f4839505e902560008b2081130004634406f80ba1eda011c001187a008c5af40519be23b6c704404d8b0e0f942bb930f1d123a1481b812322f642e436a85190faa02a43234037801e005e00b8007059615642d44017800e0b2c2ac80610afa1c8c2748007059610c42c98559002e083401b8e29226614142e9863b1eb2105c2259114809327bc14a8049196e11ac727404988ee4d2a023c00117c64c6c617403d80022b3201bc00118b2304c4278b76800f3fcc8678006805b1b7c6c44023a52a3092003c0011872008c38f8001005a008c003802f0afa3b5c7e180b3029200ac01a87950cb631ca01ac001189900be0008be8800f001c3cf8022805b448c011402b80022ee2011c001004600441e48007030e00ac2238b6a8057000400880230792162411f8c4c8047000400382db00221c8c5be85890056008c441402b8002342c1f28b8f083a008e3db839507f20fc474287170d9e3bdc8fc841703e9001e8678006803b000401640078002001c7f98c388037347c38740078cea001c38e800100362df2003c01b169e001c00d8ef30f6e3a149488b7e8037433c0008c17000e006c2c483c92019006e867800e800f006c38e80068037001c38f801080130004004401180023172003d0cf00022df40008c17001e03b42c48e77000d003e0008a28801322345ee4007800231cc0178be8800713ac0828593039e3984099400180023b7c00180f70012008c00090b307ae0044003800f0e6a21ac3dc821b0931003e05680078006) (ReplayFast.packedGroup 6 0x3a2474287870046034c0bc84d305a240dc2c5917b117642e4165835102f605fc36986d701ce03a4338864904fa01cc1758ffb04ae12246c8402380560dd4007840b0f7a1e1c3db8e89003a075c03d80b502de242c01190370d9e0d4434385930e260a0417c8c3a816b00ac1ba800f00f60bc420587bd0f0e1ee474887670f6e0f7c3a888992506456c6d987ad0c8a054c0a680b5049a09f2180c4510c59075622881d4839b11440e642ff88a210920e5c45103950226237808885f318ac04442f788e2022217ac46d01110206040808885e711ac04442ef88d20222176c47501110ba6232808885cf118c04442e588c20222170c45f01110b7e22e808885bb116c04442db88ae022216cc45501110b5e229808885ab11e404442d388ee0222164c473011107261c481c8847308e4053421f8b26087a162c401006d082e27a820a802f045c00b42c3879a0c3215fc577102d059600c8164857b03547b342bb88ce0222158c16f03e637540bc42ad82be07bc17a8106851715dc04a42678d9616e20fdcd591b8106fe6b08dc71b8101fe03f80888363389c0d8828a837b15e40fd41b19c4e1a5c34c8e38830f01a40d8417d82fa06fc0c341b984ce368a0bec17d1a8206e40de8c848093012424e8088837f06dc0df81bb19150aa634c8d9e853706ac1088d668527484c684428d803a0572131d309044908b63fe89c48107020c044422784ba098c0b4410d8dd20432058c49b01620222097c497025e02220e3c3d90751049600e815d038e08b4185822f06320de418d8387024a068c00481a32462448c5714125851a07bc38f83d3014e328491881e7024a0a4c93d41c7845a089c078801d01fa071c18b831b01e6068c1e981070e3e0dec0538ca101de03dc1f9829325ca0af442d9240844f1de400e80fd06320c6c11341c781fa0dd4078871f014e071c98183d51e7603da133cd9f0d2e369a044c2670e420222062c0770189099e1338c56853305dc7ba424184821eda133c29907ca0224133829a85330a645ba429b96360f0443e4299926a0222133c5af0111097612e8389070e050a12ec0ed070a03f2000c19300020572125c01d02ba0e141de811707c6170c81487b71d720b2a0d1ce7704ce092c864801304ba0fd40cc82930056068c1e992950b160a6480882cb06f20bc476d85590612164c1ab41a385ae068a125c01304ce4324007871f014e092c0b98ca1034d092e054802b0026003c12e90c904ce1c7c05382471942092c33c90811b4d0a6616b80d284bb004c0c6424b82de0de41ce8df080c3120c03042419d0a01868278060847f15dc2f28252847b0f0c1e6811a81c303840a183c101a503861de83c701c1018603082ca801300240cf421781a20b2a096c0d102ad049e06881808197413c0ce40b1847a090411f824b19d5009e390871f175e2e5405886cf004e033c07980cb079e15dc8b1865b0e2223340784027872602c482286ed055e0d9c7dd9045004e0e4c05886ed0dde085c367812d024d085e0f090f51afd04b682280b1004e0e4c37682af06ce43d43778d7f20863da2093c1f30536049a05cc12d02cd009e10b802707ea0dd47d5895d01621b3c822871f0dde078405c825d01e24c4408e425da2f621ac9108094817302e4069816f0532059a10bc3751f560fd44ae80b10d9e411438f8217049e458c146829b070e034c0b3812d04b90a6e09281ef0533233475b428d82de03c41c381f2851738cc34a8e3481630e4c058423b84763db402181368363035404f40b1816206c212ec25d227906a635f843b035105160af81ef13ce049a096c65b187502c6145828d07f225748228f3b075e0f4c1b5836d05be3a740588145025a140414c829b053a0aa40b38c3b0cb636946be86a521e90aa61c38d7f1a5e08bc0a88ae2853b057c98881ee85373a7435490f51af90a6638f824e825b235477b85f30259051627e81330b4e051414ac57906390a3e7088de904ee38ca146c3f920f90a2e16c8604849f03cc08380cf01fa476c0654227a462033a0cdc0f703f20e0c05f419198760544591414f87ca0fbc05f40d1833613a40a7857d0b2a0344899856f0d021a142828225022a06441a1419b829e1de4391414f8336053c030819300024cba10fc6671d6a08920cdc14f02b9058e1f28010829f06340cd814f031a09cc05392010151053e0c6816322c600441e181031f7e0f941858061044e0a2c0a781ef0256226c98786710cc1053e1e182731de61edc3dc8e850f5a1d9c748860b029e068c52d8660829f087c941915b227a3a9c09d814f0bc61adc127811f0f1a195c2dd424f843e198433d880d049e209405b8f90844f06340818fbf050e047c11380f2851706348b1801107ca458c0088ef30f6e1e648cb889a844f06340818fbf058e4a3c75442158cb60b543884191886621ea04ec09d2496430a084c3c1044d01868838215032215640f481e50082042435d82f7103201849988ec2844f240c25f42158322156499886f11a7e259c007918723ce0dd41ca839b03221bc42ac8d3f12ce00ac86c870d1d0644141ee86870a72441c25e83610022085401a8089044e0a2612381f8844f36546c984671b21085601a8089083a02a404087bd048e1e1c6ca8d9308e60a020d0c3e1050e159c10a419b818e040c8b28fd5076a066c0d0822712b6)) (q (ReplayFast.packedGroup 6 0x1c8408b818d02d5065676b80cd07aa1f0c03d830e827b164c003815282273b5c7eb87c3019a04f47a98029032a001a05ac5790b1e073c7304017816a005c2a983951a9a072473740b5802e065c279811320c9005e73780b5002e252c1fc912e802f005c1db83031e0617ca05ac3f31cde02d420983af225d005e00b87228393112c86091448387162c31c41bf809604da0a3c0f101da39f4077411981e205cc8d981ea821305c4194835301ce083a06fc0df05760bd471240df9c320b2470e405980b2037c39140fb8b0e4d7a02cd2cb01a2037c0538273031a1de40008095001e0b2c8c9917f250600bc329876500b23a1494880a881bf0424030c1170e3e005e007828d0022005c07d81931bce00dc04a4017802e063407d80610286067c120821a80c3004400b80fb00c200d200bc119001e005c04a801101520a2c73a80de8233482c07dc0fb033200441f2828b1d7a194c0e440fb8022003c00b80ab001e092c0c940df80ca00ba01bc5af006e3c440c64037a28e00da050c10702be08bc0f74087997e35f45b282690e06331a038c1fb037d00de03884e50b5e003c01b80a1010d01c60ed85af006e01c4050800f010f01fc65140718b5e00dc07d8779073e0fec043857d1eca04643a381ff01be0ebc195888b038615b437a814706e601c420b41198b5e00dc07d8779073e0fec043800f042e084c08c80df1ea5085e10b842f04d5085e2d7803701f61de41cf83fb010e1c0c0efc7050091021e2d7800f03be1d1c04380671f3903ee2be8e7704fe1de42d7803701f5076e73b85af03b503ee6cc8d7d04ba0ab402340378ef203ec01b41e3a3a204da0efc5e7007e3ffc10940878432084c2b481fd010e04620edc779001e005c2be81ef020e09fc988815e83af12b4097415182a202520e8c4ab1cc1072e35981b1014d0536082814c82f703640bd419b994e0bbc6574185991a0b7c6434149830a052417982ef19b9061671f8cd905ee390a0a4ccd505a6390209dcd7905e635da090ccfd05c2396a086cffd2066043481841138ad215ac2a88f60816f359c6b182c91ac902660908e1b1c460bcc66740558dca23d201cc185007236ec16b8dc280730bbc16f8db480670254032819b031a13d4348801d07ca0c2c1e0833f006608d408e4033812a0f0498785770812262475e87b90ece4a0c8ad82a50f5a04ec35b82fb0fba030c6cf400b87820e9498780a7098213d46c18577067e1d9c748928322b63a9c3888149006602dc15382a50d82044c6be87ad013204ec35b82fb0f161f143ee800b0072030c02a8e191de217f407c861680cb072c032819ba52e0632084d297001d019604a857701a24a5c16587231dd204240328f208213025400081090336392a0e5c19907ca1c8c33581c989d202541e084090f6e1ee43b3872a82a3054414641c7a2c6003a0d3c22f12c505d613980ab02ea00d20d0c193012a00d40ae864f0eca3a2468c8355035e034405541859b7e36dc16d8dca82ff084448e41538e42064a05dc0bb02a505ee27e857900e63c5a0bcc0a702f22a8c0bd893514a905ee0bc8aa3014e16bc4758a4082f3100411c4153850e1fd2039d0dd1eb23c9c09b405780e6015c16d82f51c3d05361d68f94827308dc7634007800e0b2a096c6d90339048609082ed05763322090cccd01123862088c1cb0f8e0bfa085c4eb001d038e37e85ee8103097c3d3931880ff020403f81068157066438e815316de05344f2819902f2005c5278b3523221edc74287bb0ec60f941c4807d02162d14096865324a2038c75e81491dce158c0e481d1015613b44c78b7a821705344f2815316de042c527801702722b12085c14d053e279459a81b300fa042c56280bb0525042e59a814d13ca054c5b791910f7a1e1c3a787b71d0a06642bd838900fa0efc5bf83e50b1e196c75e856309ce23ec38c8b4f0ce21344073810b02221cec090869701660a0c0e3822f16b505360a6815316dd05360bd8b45029a2dfc1f2817f16b60f140cc865b030a2d3c0d0840504561edc2b1858f09e6041474288b6834305fc1288b5a830b196c1f282c3034105fe0cc817f0e422dba0bfc1391e222b120bdc19920f605e6562815302722dba0a9c7210331053638e819882730f0c1f2887d033104b61d0819880df01bc77940e98c3a1fe2070d0bb01e1033e07980ed01e233d406740d381da041c080902901e102fe71282dd1c4102d60ef85a9004501ce70e8e2105b238aa02bce1b05ca385a011c395073a008c007801307363ff402b80471af9015e1cd80730046003c01581d703b602d402b819f02ce258415f80d280af076c0eb802b0046003c039839b016a0f947fe8375262217dc053805712c22b8a05acffd1dbe01ec0b9803d02de356c1ba88c10f7a1bc43c388291bd501ce011800f012e00ac0eb81df03b606cc1cd91af1ffa01cc05a8009034e379469a8d5b1bb204e412480bf0a1a06143ad87ed03c502fe6f281f50a2a3f141b88de2816b0f0c05a816703da091c69b8dd9063e1bec6ff40b587ca0dd405a822f03f2091c1438d5d080a1edc378892e816b356c6ec83511f9d01ce0ce80bf008e08c2011c11700460e740084023858a00d4011800f08020dd400e80e100e602d4743812c80e7003c00e80d309a6085a011c00f005610041ba807b003a102c07087b70f7a) (q (ReplayFast.packedGroup 6 0x96412d83f90ca600740168f1f0d820a8c112830503522372016c01d10b621943e08407249e03c41c481f28057001c007802700210006016863f0c52011c1c7839506ea0914003800f004e194c000823d00220f9420387bd0f0e00ac0c98083050100060038001001d00b61c7839506ea001c00780270ca613d43828057009200b4094805900030a8404a800122fd016611e801107ca101c3dc87930f4a3a44985802f0ae20a2c0fe815d046600aa016c6a7000e003c37d804704b613d41128fdb0059015e003800f09ea12b40998007020a003a023c007095e003a020c6df25dd00ce1f2871f0036007401982b0806b0f9434890b91d0a00d4032930f044500d6003912d001d008e00e816d02d20a640c0400b8d220f9400d8007001e008c04a80651bce002c1114023800e003c896857d0082087a00dc163003a001c00780230406015c02c823d0e4613d42fb881b006a02546cc8d8d003602b420280b320321edc099807b1d12039c0918118806b001c00787230bee13d440d80590d22015c011820300ba017c01a863f087e155429984930ffa1ab201ac02304061c8c3488007001e13d402e805f0bee206c030805b008e1bb41a2803480c3001c00787230bee13d440d805900ae008c10187050e02382c70786ad05de1ff4703405f84061a44003800f09ea017400e8f7f08620aaa02ec01d000e08440d58d5f1ac61c0c38286fb0de20a6c05b8d6b1ada177430181cd0fca0c02020c5c90081016e33f839e80b3015c02c872280af008c02b810680b3008c1018d99003a008c003800f09ea17dc40d83ff073e016438182b31e3501661cf8007001e13d42fb881b026604dc33487030df61bc478d8043056a0c44359843b0ba5015e00e80f101de3dc407640418b26098a011c7230046001c00784f5008217dc40d80571afa016402d8b650c7e021c13a82ed1b1e1c1c15b4059803a03c407792950201015e003800f0bee13d440d8013004600743fe82cf0132015c02980950e02453c07880ef01da0afc0794057873608ea011c007001e023404b8093004613d4020801300a6013402b896f00b2043468d87fd269e07740ec80c90b4e21ec0d24059867247dc0ac85571ba5015e04a8007001e17dc27a881b047a007402b85bd0c6e072c32990310d5a051c89e4057889e21547a6812921210106003800f0e46010478980f900ae008c2f98077041a366202bc007001e13d42ac869f0942164c04c8051000e003c27a81cb0952098a020c723000e003c13684f50ab2073c25085930082131c02b809903a204c202bc4c70ab2001c0078023018a083429b80479c1638341648e0e808313d42ac859322364c1c07c821f0d5202c4049812901ba243c29a401d808e010400e870500b2080c6cc4047800e003c13980a7008e0072028c0371d89011e19281d91fa90076003800f22c6007201bc045037d0076003800f00b2007401b809506ea0f3c023805104e6029c27a80570206165c06881f51892222202bd04f01a206ba028c059033a413c0934047803a00dc04a83cf1dbe053c1ba88730f82101c008401d80a2001c0078edf003a39fc0a78273014e13d402c8037012a0f3c02e805f00ae1ab48a780d1008e0434296886b0f72101c065405780ae0344080405f9dba46bc058405d80a2001c0078273014e13d402c8edf00ba3b948408edd235e075c359405d800e003c00e8e7f00b2014410180f5008e015c6cb86ad0026043202bc059006e02541e7801d1cfe03bc07686d901f50146003800f003a39fc02c8051040603d400e8e7f1dbe016482480470dda36ac09680a9006a47ec015405180ae01446d74057800e003c13980a709ea36b2028c007001e09cc053863f05da0aec65289291c0d011e02c8edf030207d406091fb0201007600e8007001e09cc79180a6803b00dc003800f00820074068805c803b001c0078edf008201641068273014e13d41cf8e0b003a258c050804700a2496402f8d16803b007407e40479dbe016401b80950aee011c00482011b3a0a2407e4041800e071a00ec059006e02542bb83cf1dbe03cc07780f7020e0a1c978400780c2001a00ac0e7078e0bc47a386d9209e0d744358245059a3a441718eb703d9001e391801502a61c8c03f839d000e016470282430dde015a003c041000e01fc391839d0346007405d80ea803b1c8c0d1828d061600d400e8345006235f2020c72300fe0e7437781e903ca010426d805780fa1c8a003c07f0e460e7400a8117012a001c09e8559074e25d40b08ed704121fdc2258539013a1bb4251805680ff045c146830b0e4601fc04a8171073a033407580ab1b324bec81b40eb9dbe02a2066c0950e46068c05dc0a7017600ba03fc3d50225007600e872280fb068c146830b03c235f400ec1251b31005e6ab8016802b1c8c00a807d00fe066400e81b302a234b402c83f71d9e1dfa03fc01d00fa054408b8015059606cc10281771a960af4696407d802a06cc3bc8baf02fd005606880ab002a06cc03e8151003a4cba03ecbaf0e450056391801d0366068408b80a7194206cc1ea801501520fd44ae8ca31a46380c07540158e42045c00a800702a601f40154015802a155439080150ab201fa00ac721032a0054825807e802b05ac76b80cd1fae0f543e18015032a1c8475d807e82d706541ea87c31fae) (ReplayFast.packedGroup 6 0x8843118109252500ee00d81a3023e15640f692810346002400080a701e6091c17c8dfa8043006c003801d012a003c0f9812b079e15dc1f8803b03de0f4c06d8021007a238485c865310d60b047478285192203940af403d8002029c33886791196079a01dc0070aee0f3c00e81f30002029c007865b042a23842d981e68043001c2bb83cf003a07cc000801b014e003c010865311c219c433c905d03cd0086003800f01b6006c0458e8f1dba3b248a08532801300840048619000e003c019803b07e6009c1c98efd23fa257402181650c3247f4717803d02a5010e3768560807700cc0049049239a0fd401d8897008e03940214047800217b489b866e8087002430c8265001a00ec8078075116600840008165049e051401ec7010e0605f201dc0090c32099400690490066001c007841501b602ba015c78100350086003800f0042041401089bd001100860048619000e003c010813f09d604d2010c0210053001c007802700650086004861900360e7438082208017007408e811f0306063a004c00b00523a340198399000e003c07283b300120f5c37b83370dda1c0482281a3173a0074015808f1dd614e4010402b8066002c0148e8d07321bb4380800101ca0fd4822800903462e74021809f1dfe3e0c29b844d004100a6019802910a20022014c7030052002400d83d30016001c0078ec901b60872014c01b01ca0e6411b402380560402010c34500e207d2004c00b206600cc01480210dda35f438186f71c26008c09c802d00120d140e98d39063e0572016c3f31d021fa2011c007001e002c8198d7d012a01ec000802d004e18141b7871b02e2093c0508941004500b60058001014e001c007802d1abe0d140ba812a805b00740348eeb0672068200bc01d01e203dc00b896c804300a4019800b206600046be802d0bda0624352866f0c821934866800b0922123424380950dda00ec1348020807737d46f98df91c02144c01d8110805b002c8198d7d06ea00cc000803d005a09a437b8dff063602e41e88923082500f600590331afa00a404a8001014e00746fe86f70dda09a471d8dd701e603c42f486b50c1e0d1c1e7857711c217943398254806b001c853800e8067000439140298016001c007912d0afa001c00780d9000217b40c48641091e123425940238002029c00e816f129207e2010c001014e007400380f1021e08fc07b400b8e06002a00bc00711a2003a005c0230ca6002c3148001014e0074003800f002e0ae409b84d5004200cc7d580f70d360382010c6530c52000405380211cee062c04a40218002029c00e8007001e00a48564017804617b40058001014e0074003800f002e00d40c480cf0042190201ac01d01e203b41f18653006a44e404a40358002001c0078e47052e108200bc00b000e003c01983d303463b2442890a7020e0ecc37b8095066a005a019c0230ca6002c079801d01e2162c0038001014e003c1e6835901ee053479d40238016008c6d2802d800e0004053800f0cb62e240794023800e003c052802280533c440674023800e003c27581e2801740646c68d9904de328a000c007001e13d400584c90016001c0078f230e3e006c0058007001e0e3c1b18023005a025c047800100160e3c17e90e3000e003c06380290066174c4b786df087500ce31f800b071e0bf487183d7000e003c27a801d0396198c114836f26da3d5489381148003001c007802d011e1c7c000800b07ae13d400e8e2f1026344c07380d7012a01944c6897b02d900b6011800b000e003c1c7836305fa438c009800b003a061c04f806b06de1b8c36f887880474af4005838f05fa438c003800f09ea1a7c43c400b8e3e0004003800f09ea002c00d838f008e008c95e802d00661d6401a90d5007a38bc30f821f039500f613d80b10aaa0b7c1708cd0806b13d431b89bd1c5e04d2019c38f05fa3e8435680550c7e0eb47f080e3045a3e7c04c402d8dca252c1c782fd007a3e840248055229e0eb481880431f0615541334023808e002c38f800100360e3c003800f09ea00b43fe803d0092453c9a78043039619c40268097004600d44208032809b453c06f8def0dde056a024c7fd071e0bf431f90330132038c37983ad11e900f63fe8759007a04bc807800d1df100f64539030805b011c005871f0002006c1c78007001e13d4348801d1afa00b413b827500921d6401e8cd121aa388494d8e3701861f743f18f1d0fe2018c6b39035067234f437c8e2b038a02fc28981d4807b00040248007001e13d401e89bd0269012638f8d7d005a011c13482750016006c1c786ad007a32fa023c00b0e3e000400d838f000e003c27a801d01da03c403780f6807b1c7c000800b003618dc717838f0dda1bdc671402d80161c7c00d838f1b31002e38f8001000e003c00d80470e3e08f4016801d044e0124005804d1afa00f40509029005501360038279001d0126016871f0002001c00784f50236050c98881a71ebe3ff481d81de80171c7c003802d001e13d4005932d053900b638f80ed047a0124083800b00590126000871f000e006c00780479296014c026402d8e3e007411380d28057063c988815680030004003826d001d005e00e80f101de070c07e4001800e003c00084f502aa082a000c007001e17dc0008017000e003c0fb800180560f0c1f28001008e)))) (q (q (ReplayFast.packedGroup 5 0x42c784fd008a14ec49880ff212e06f42458012802b000425680170046005403680b50025008e0008011095a13f4011401780020044256802109fa005c011cf25025d00862d48000803b004c0368014802700042d480131dce0054094801c8007000427e858f0af204140018970803b217c8ba401b82f6000200bc485002b00042bc90dd025224c2009c00109fa15e43588931025201ca008c0010b1e1c0484b400f85be0ba467c400ba2b20002004c55b0001001e2798000800b05042b74001801200cc00080050366001c00790a710a20682000c0010e460e64003800f09d6429c04a800901b6002c0028001014e00747648133208a0ecc1ee80e702ea004c00880f0802700241eb9215040d0046002801d03d648a40b9400b882a00ac004c013000e003c08280050366002400084eb0016004406c802900360e649968d07049e1a3409a92991e350046003800f09d63b84009400b800e003c2758013020a04cc009800b005247a400d400b800e003c06c8013001600140d98007001e004401381a0802700cc009801d002a07ac00b80350129005e1e68001014e196c00280071d6e402c8bf885b017a052c14840158002029c009865b0cf236947688da68027002c08d8007001e429c0f6801d023a07c40038001014e094c04a400b880200ca002c193000a001c029800e800b002c0098033012a001c007834d0346001c00780270002029c00e8005014620f408e40058aee001c00787e907760ebc0d1802707e60e5400080a7002a07b475b865b10b623847448e850ce245ec51280050d9e039c01680790216133a00ac001014e179401740138016025400080a7003a001c00781f30aee00cc1f980270726079c2f28ec903dd002e00b800b02a6006a005c0950026008400d81a307ea42cc79d83b10046002c00480ef023e067c15780312621002e00080a7003a413c2c3886b10e23a443bb8eb7023a002c0b380151709008e0048023020200c41574021873a006a009c007001e004c1ce80908027001c0078013003600840048007001e009415786ad229e0f447638097011a04341d98f991809009613091af215e02042de81e907a23b1c37c85ea8043009404a4017812a002400080a7000e003c00d8021073a15640d1803b002e4a0401286ad229e025c9a782f91c65009600080a701e603dc07783cf0aee085200bc0950076000400d81a30ab20e7400490b303c2005c157828f0312088200bc2c7000e003c00b8221020a009201dc00100360e74003800f03460c9c2ac8009014e007432d811d023e0fc42c5803b07ea42cc79d80b907620bc407981e106f21ab42ac82451db6) (q (ReplayFast.packedGroup 4 0xbc0158039002606b4846800a805700e402584350b823ccc0178f8f0056011a01ec04b086a170401e403980aa015c0ec8f83007e09c40ec81870a5200e202bcf0900ab04bc7c0803d9e6600f2023c01303550096023813b05ee0b4c6ba401799b2335c16f8cdc800f001c01b8434800703fc0014001802e009400082e11b990006000802500aa33bc67b82dd0e02048202ac025000201546778cf705be33fa02ac05505a60b8472e40559cca0ba472a4025804a374465882e7002f3714000ccb10002022400b80251ba1005e658800105e63732000c05700b200a4005800100960154762801680ab00a402a8000802f005c732405980ae339c67f85f11266002a02bc05719ce015467e82c9005233da02bcdbd05aa0b4c02a80291cc5015602985230079014e005803d009610d42e085bd1162142a026c1851911003e0078cf105a6395a024c2e905be3222023cc99192a0bbc64e40019f8e0002021cf4b000100f614a800080772a9c000403592620002019d175000100c62d28000805f1544000402d8e3a0002015c591000100a62738000804f1c8400040258b5a0002011c57b000100562bc800080271574000401182f2000400884fd03720004009801109fa005200bc2ed1cd100566d282a91b45004e00084fd0af200547ac90dd026e) (ReplayFast.packedGroup 3 0x1147e48034800f353c6aa82df1aa1000e0048037211a3a8c0428b89000e01440068027002600b40188011000606c45f588f31f1e10dc19c802a800716fc0018034805730ec0c892ff18bd00360178009005600348468052805700bc0048015089e217c2e485bd0066241c7d640178056005c69481b503820b846b740178056005c69481b7193a0b7c64b400b805e002a015c04d008e35141708d4680171c1401c803d007200ac01f801301d200c401a800b0076208406a835b07f601047994043809610d42e090f2807f00fc0214047809a01241698d42807f3e040198f33002a3eb2007c00f1cce34041708e5e8057))) (q (ReplayFast.packedGroup 2 0x10d42e0908d005e004c165802d0dde00c400580190136000401d800d0012001c762800f1d46004c01784350b82002c00f8e770046010c0028fef002e090c0bc86d90cb629aa005c00700463aac2858f8e800f012c02787468007004c001802f0596002400687010dde002c6d580070a3a36fc6e182d31952) (q (ReplayFast.packedGroup 1 0x29840018024800b00140368067006900160098001001200bc002801d256d001600a80010965000e0a481bb033632aa000c0290006006c0048003000e) (ReplayFast.packedGroup 0 0x421c140148701001200bc0008005025e01e4009914f0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34422 : (runProg 6 (evenMask 217) (s34422,get4 s34422 0) p34422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h24 h42 h62 h63 h64 h80 h84 h88 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4806 u42 42) u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R (R Z7576 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z160,Z3997,Z160,Z160⟩,⟨(R Z1014 u24 24),Z4974,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1848,(R (R Z6749 u16 16) u80 80),Z1848,Z1848⟩,(R u103 Z2816 103)⟩,⟨⟨Z334,(R (R Z4227 u42 42) u106 106),Z334,Z334⟩,⟨(R u93 Z1287 93),(R (R Z5120 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2075,Z6872,Z2075,Z2075⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z530,(R (R Z4527 u42 42) u106 106),Z530,Z530⟩,⟨Z1421,Z5298,Z1421,Z1421⟩,⟨(R u45 Z2383 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4855,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4067,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1101,Z5007,Z1101,Z1101⟩,⟨(R u102 Z1961 102),(R (R Z6780 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4274 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1328,(R (R Z5173 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2212,(R (R Z7111 u24 24) u88 88),Z2212,Z2212⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z556,(R (R Z4655 u42 42) u106 106),Z556,Z556⟩,⟨(R u29 Z1468 29),(R Z5346 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4917,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1797 103),Z5643,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2677 u84 84),Z7691,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z271 u38 38),Z4124,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1145 u88 88),Z5061,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2012 103),Z6807,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2946⟩,⟨⟨(R u65 Z441 65),(R (R Z4342 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,Z5210,Z1362,Z1362⟩,⟨Z2247,Z7241,Z2247,Z2247⟩,Z3372⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨(R u29 Z1503 29),(R Z5408 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R (R (R Z4945 u42 42) u84 84) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,Z5738,Z1826,Z1826⟩,⟨(R u102 Z2763 102),Z7797,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4164 u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1194,Z5092,Z1194,Z1194⟩,⟨(R (R Z2054 u38 38) u39 39),Z6840,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R u124 Z3033 124)⟩,⟨⟨Z499,Z4428,Z499,Z499⟩,⟨Z1394,Z5243,Z1394,Z1394⟩,⟨(R Z2290 u106 106),(R (R Z7334 u24 24) u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3433⟩,⟨⟨(R Z612 u80 80),Z4772,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),Z5458,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4815,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5528,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z166,(R (R Z4023 u42 42) u106 106),Z166,Z166⟩,⟨(R u29 Z1050 29),Z4981,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1857,Z6756,Z1857,Z1857⟩,(R u103 Z2823 103)⟩,⟨⟨(R u103 Z341 103),Z4233,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1304,Z5127,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3102 124)⟩,⟨⟨Z541,Z4535,Z541,Z541⟩,⟨Z1430,(R Z5317 u84 84),Z1430,Z1430⟩,⟨(R u45 Z2395 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4884 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1736 u42 42),Z5598,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2628,(R (R Z7663 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z207 1),Z4083,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1116 u24 24),Z5016,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1967 102),(R (R Z6784 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u128 Z2871 128)⟩,⟨⟨Z380,(R Z4290 u84 84),Z380,Z380⟩,⟨Z1345,Z5183,Z1345,Z1345⟩,⟨Z2224,Z7180,Z2224,Z2224⟩,Z3321⟩,⟨⟨Z560,(R (R Z4659 u42 42) u106 106),Z560,Z560⟩,⟨(R u29 Z1477 29),(R Z5358 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u128 Z2473 128),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3849,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,Z4925,Z942,Z942⟩,⟨(R u103 Z1808 103),Z5667,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2694 49),Z7735,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4130,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1160,Z5068,Z1160,Z1160⟩,⟨(R u103 Z2023 103),(R (R Z6819 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R Z7293 u16 16) u80 80),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3390⟩,⟨⟨(R Z586 u16 16),Z4753,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5425,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z4953,Z991,Z991⟩,⟨Z1830,(R (R Z5769 u42 42) u106 106),Z1830,Z1830⟩,⟨Z2773,Z7818,Z2773,Z2773⟩⟩,⟨⟨Z302,Z4174,Z302,Z302⟩,⟨(R Z1198 u88 88),Z5098,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6848,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z508 u106 106),(R (R Z4443 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1407,Z5252,Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R Z7339 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3455⟩,⟨⟨(R Z616 u80 80),(R Z4784 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5489 u42 42) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,Z4827,Z767,Z767⟩,⟨(R u128 Z1645 128),(R (R Z5544 u42 42) u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2591 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,Z4049,Z176,Z176⟩,⟨Z1065,Z4987,Z1065,Z1065⟩,⟨Z1864,(R (R Z6767 u24 24) u88 88),Z1864,Z1864⟩,Z2840⟩,⟨⟨(R u103 Z345 103),(R Z4254 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1315,Z5138,Z1315,Z1315⟩,⟨Z2193,(R (R Z6974 u24 24) u88 88),Z2193,Z2193⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z545,Z4567,Z545,Z545⟩,⟨Z1445,(R Z5328 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2412 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z4906,Z907,Z907⟩,⟨Z1754,Z5604,Z1754,Z1754⟩,⟨(R Z2652 u60 60),(R (R Z7671 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R (R Z4095 u42 42) u106 106),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R Z1121 u24 24),(R (R Z5038 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z6788 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z402 u88 88),(R Z4298 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1353,(R Z5197 u84 84),Z1353,Z1353⟩,⟨Z2235,(R (R Z7195 u16 16) u80 80),Z2235,Z2235⟩,Z3327⟩,⟨⟨Z564,Z4680,Z564,Z564⟩,⟨(R u93 Z1486 93),(R Z5368 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,Z4931,Z954,Z954⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R (R Z2731 u101 101) u125 125),Z7769,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z284,Z4140,Z284,Z284⟩,⟨(R Z1170 u24 24),(R Z5078 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6823 u24 24) u88 88),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u63 Z3011 63)⟩,⟨⟨Z471,(R (R Z4393 u42 42) u106 106),Z471,Z471⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R u124 Z2274 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3397⟩,⟨⟨(R Z591 u16 16),Z4757,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5436 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z4960,Z998,Z998⟩,⟨Z1834,(R (R Z5839 u42 42) u106 106),Z1834,Z1834⟩,Z2787⟩,⟨⟨Z317,Z4194,Z317,Z317⟩,⟨(R u29 Z1255 29),Z5105,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2063 103),Z6854,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z512,Z4456,Z512,Z512⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨Z2329,Z7345,Z2329,Z2329⟩,Z3462⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4788 u84 84),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5499,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2551 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4839,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5568 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4058 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1082 93),Z4997,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,Z6771,Z1868,Z1868⟩,Z2852⟩,⟨⟨Z354,(R Z4264 u84 84),Z354,Z354⟩,⟨Z1321,Z5144,Z1321,Z1321⟩,⟨Z2205,(R (R Z7075 u16 16) u80 80),Z2205,Z2205⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R (R Z4649 u42 42) u106 106),Z550,Z550⟩,⟨(R u124 Z1452 124),(R Z5334 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2435,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z4910,Z929,Z929⟩,⟨(R Z1788 u39 39),(R (R Z5633 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2662 124),(R (R Z7678 u24 24) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z258,Z4105,Z258,Z258⟩,⟨Z1140,(R Z5057 u84 84),Z1140,Z1140⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6795,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u1 Z408 1),Z4320,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z5203 u84 84),Z1357,Z1357⟩,⟨Z2239,(R (R Z7227 u24 24) u88 88),Z2239,Z2239⟩,Z3335⟩,⟨⟨Z569,Z4738,Z569,Z569⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R Z5398 u42 42) u84 84) u106 106),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2502 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z4938 u84 84),Z979,Z979⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u62 Z2745 62),Z7776,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u102 Z288 102),Z4152,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1187,(R Z5084 u84 84),Z1187,Z1187⟩,⟨Z2048,Z6831,Z2048,Z2048⟩,(R u63 Z3018 63)⟩,⟨⟨Z488,Z4402,Z488,Z488⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨(R u124 Z2278 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3418⟩,⟨⟨Z600,(R Z4768 u84 84),Z600,Z600⟩,⟨(R u93 Z1532 93),(R (R Z5447 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R (R Z7489 u24 24) u88 88),Z2522,Z2522⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3986 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z4967,Z1005,Z1005⟩,⟨Z1838,(R (R Z6719 u24 24) u88 88),Z1838,Z1838⟩,(R u63 Z2796 63)⟩,⟨⟨(R u103 Z330 103),Z4212,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1267 29),Z5111,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z2068 102),Z6861,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z522,Z4496,Z522,Z522⟩,⟨Z1415,Z5273,Z1415,Z1415⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7371,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3467⟩,⟨⟨Z714,(R Z4795 u84 84),Z714,Z714⟩,⟨(R u93 Z1590 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z722 u77 77),Z4809,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5525 u42 42) u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2577 49),Z7581,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z161,Z4012,Z161,Z161⟩,⟨(R Z1015 u24 24),Z4975,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1852,(R (R Z6752 u24 24) u88 88),Z1852,Z1852⟩,Z2817⟩,⟨⟨(R u103 Z335 103),(R (R Z4228 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),Z5121,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2107 u42 42),(R (R Z6889 u24 24) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z531,(R (R Z4528 u42 42) u106 106),Z531,Z531⟩,⟨Z1424,Z5299,Z1424,Z1424⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4861 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5591 u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2616 113),(R (R Z7660 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4068,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1102,Z5008,Z1102,Z1102⟩,⟨(R u102 Z1963 102),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4276 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1335,(R (R Z5174 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2217,(R (R Z7112 u24 24) u88 88),Z2217,Z2217⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z557,(R (R Z4656 u42 42) u106 106),Z557,Z557⟩,⟨(R u29 Z1470 29),(R Z5347 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3845,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R Z4921 u84 84),Z934,Z934⟩,⟨(R u103 Z1798 103),(R (R Z5656 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2682 49),Z7706,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4126 u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6811,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u62 Z2953 62)⟩,⟨⟨(R u65 Z446 65),(R (R Z4344 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z5211,Z1364,Z1364⟩,⟨Z2249,Z7257,Z2249,Z2249⟩,Z3380⟩,⟨⟨Z580,Z4747,Z580,Z580⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5418,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2509 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R Z4947 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,Z5739,Z1827,Z1827⟩,⟨Z2764,Z7798,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z293 102),Z4165,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1195 u88 88),(R (R Z5095 u42 42) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2055 u39 39),Z6841,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z502,Z4432,Z502,Z502⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R (R Z7335 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3434⟩,⟨⟨(R Z613 u80 80),Z4773,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1556 29),Z5459,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z4819 u42 42) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5535 u42 42) u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z167,(R (R Z4024 u42 42) u106 106),Z167,Z167⟩,⟨(R u29 Z1051 29),(R (R Z4984 u42 42) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,Z6757,Z1859,Z1859⟩,(R u103 Z2829 103)⟩,⟨⟨(R u103 Z342 103),Z4235,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,(R (R Z5131 u42 42) u106 106),Z1307,Z1307⟩,⟨(R Z2133 u106 106),(R (R Z6938 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨Z1440,(R (R (R Z5320 u42 42) u84 84) u106 106),Z1440,Z1440⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7406 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4885 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5601 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,(R (R Z7667 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),Z5017,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1968 102),(R (R Z6785 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u128 Z2874 128)⟩,⟨⟨Z392,(R Z4293 u84 84),Z392,Z392⟩,⟨Z1346,(R Z5193 u84 84),Z1346,Z1346⟩,⟨Z2229,Z7181,Z2229,Z2229⟩,Z3323⟩,⟨⟨Z561,(R (R Z4660 u42 42) u106 106),Z561,Z561⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5363 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u128 Z2475 128),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3850,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z4926,Z943,Z943⟩,⟨(R u103 Z1809 103),(R (R Z5687 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),Z7741,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z4132,Z281,Z281⟩,⟨Z1164,Z5069,Z1164,Z1164⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z6820 u24 24) u88 88),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R u124 Z2987 124)⟩,⟨⟨Z460,Z4370,Z460,Z460⟩,⟨Z1374,Z5223,Z1374,Z1374⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3393⟩,⟨⟨(R Z587 u16 16),Z4754,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),Z5426,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4954,Z992,Z992⟩,⟨Z1831,(R (R Z5770 u42 42) u106 106),Z1831,Z1831⟩,(R u102 Z2776 102)⟩,⟨⟨Z305,Z4176,Z305,Z305⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6849,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z509 u106 106),Z4448,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R Z7340 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨(R Z617 u80 80),(R Z4785 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5490 u42 42) u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2532 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4828,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5546,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2600,(R (R Z7640 u24 24) u88 88),Z2600,Z2600⟩⟩,⟨⟨Z178,Z4051,Z178,Z178⟩,⟨(R u93 Z1070 93),Z4991,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1865,Z6768,Z1865,Z1865⟩,Z2841⟩,⟨⟨(R u103 Z346 103),(R Z4256 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,(R (R Z5141 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2197,(R (R Z7056 u24 24) u88 88),Z2197,Z2197⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z546,Z4568,Z546,Z546⟩,⟨(R u124 Z1446 124),(R Z5329 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4907,Z926,Z926⟩,⟨(R u102 Z1757 102),(R (R Z5610 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2653 u60 60),(R (R Z7673 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z247,(R (R Z4096 u42 42) u106 106),Z247,Z247⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z6790 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4300 u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1354,(R Z5198 u84 84),Z1354,Z1354⟩,⟨Z2236,(R (R Z7196 u16 16) u80 80),Z2236,Z2236⟩,Z3329⟩,⟨⟨Z565,Z4734,Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R (R Z5375 u42 42) u84 84) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3596⟩⟩,⟨⟨⟨Z87,Z3857,Z87,Z87⟩,⟨Z955,Z4932,Z955,Z955⟩,⟨Z1819,Z5694,Z1819,Z1819⟩,⟨Z2734,Z7770,Z2734,Z2734⟩⟩,⟨⟨Z285,Z4143,Z285,Z285⟩,⟨(R Z1171 u24 24),(R (R (R Z5081 u42 42) u84 84) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6827 u24 24) u88 88),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u63 Z3012 63)⟩,⟨⟨Z476,(R (R Z4394 u42 42) u106 106),Z476,Z476⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨Z2275,(R (R Z7300 u16 16) u80 80),Z2275,Z2275⟩,Z3399⟩,⟨⟨Z593,Z4758,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z4961,Z999,Z999⟩,⟨Z1835,(R (R Z5843 u42 42) u106 106),Z1835,Z1835⟩,(R u63 Z2789 63)⟩,⟨⟨(R Z323 u39 39),Z4198,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1260 29),(R (R Z5108 u42 42) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2065 103),Z6856,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 Z3086 124)⟩,⟨⟨Z513,(R (R Z4486 u42 42) u106 106),Z513,Z513⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7346,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3463⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4789 u84 84),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5509,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z776 u77 77),(R (R Z4842 u42 42) u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z189,(R Z4059 u84 84),Z189,Z189⟩,⟨(R u93 Z1083 93),Z4998,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,Z6772,Z1869,Z1869⟩,(R Z2861 u64 64)⟩,⟨⟨Z357,(R Z4266 u84 84),Z357,Z357⟩,⟨Z1322,(R (R Z5150 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2208,(R (R Z7080 u16 16) u80 80),Z2208,Z2208⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z551,(R (R Z4651 u42 42) u106 106),Z551,Z551⟩,⟨(R u124 Z1455 124),(R Z5335 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2456 u64 64),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),(R (R Z4914 u42 42) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,(R (R Z5634 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u124 Z2665 124),(R (R Z7679 u24 24) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z261,Z4106,Z261,Z261⟩,⟨(R Z1142 u88 88),Z5058,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2009 103),Z6799,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u1 Z414 1),Z4322,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R Z5204 u84 84),Z1358,Z1358⟩,⟨Z2240,(R (R Z7231 u24 24) u88 88),Z2240,Z2240⟩,Z3337⟩,⟨⟨Z573,Z4740,Z573,Z573⟩,⟨Z1500,(R (R (R Z5399 u42 42) u84 84) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z4939 u84 84),Z980,Z980⟩,⟨Z1823,(R (R Z5732 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u62 Z2749 62),Z7777,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4161 u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1191,Z5088,Z1191,Z1191⟩,⟨Z2049,Z6832,Z2049,Z2049⟩,(R Z3023 u60 60)⟩,⟨⟨Z491,Z4404,Z491,Z491⟩,⟨Z1385,(R (R Z5240 u42 42) u106 106),Z1385,Z1385⟩,⟨(R u124 Z2285 124),(R (R Z7308 u24 24) u88 88),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3422⟩,⟨⟨Z605,Z4769,Z605,Z605⟩,⟨(R u93 Z1534 93),Z5448,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z7490,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3670⟩⟩,⟨⟨⟨Z141,(R Z3988 u84 84),Z141,Z141⟩,⟨Z1009,Z4968,Z1009,Z1009⟩,⟨Z1840,Z6732,Z1840,Z1840⟩,(R u63 Z2802 63)⟩,⟨⟨Z331,Z4215,Z331,Z331⟩,⟨Z1278,Z5115,Z1278,Z1278⟩,⟨(R u102 Z2069 102),Z6863,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z524,Z4516,Z524,Z524⟩,⟨Z1416,(R (R Z5292 u42 42) u106 106),Z1416,Z1416⟩,⟨(R u109 Z2359 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3488⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4799,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5515,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z724,Z4813,Z724,Z724⟩,⟨(R (R Z1628 u24 24) u64 64),Z5526,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z7582,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z164,(R (R Z4021 u42 42) u106 106),Z164,Z164⟩,⟨Z1042,Z4979,Z1042,Z1042⟩,⟨Z1853,Z6753,Z1853,Z1853⟩,(R u103 Z2819 103)⟩,⟨⟨(R u103 Z336 103),Z4229,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),Z5122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z536,Z4532,Z536,Z536⟩,⟨Z1425,Z5303,Z1425,Z1425⟩,⟨(R u45 Z2386 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4862,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5593,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2617 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4069,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R (R Z5014 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u102 Z1965 102),(R (R Z6782 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2867⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4286 u42 42) u84 84) u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨Z2219,(R (R Z7173 u16 16) u80 80),Z2219,Z2219⟩,Z3317⟩,⟨⟨Z558,(R (R Z4657 u42 42) u106 106),Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z5348 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u128 Z2467 128),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4922,Z936,Z936⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R u49 Z2688 49),Z7733,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z275,(R Z4128 u84 84),Z275,Z275⟩,⟨(R Z1147 u88 88),(R (R Z5066 u42 42) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2021 103),Z6812,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u62 Z2964 62)⟩,⟨⟨(R u65 Z447 65),Z4349,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R (R Z5215 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2260,Z7259,Z2260,Z2260⟩,Z3382⟩,⟨⟨Z581,Z4751,Z581,Z581⟩,⟨(R u29 Z1505 29),Z5419,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),(R Z4948 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,Z5743,Z1828,Z1828⟩,⟨(R u102 Z2770 102),Z7803,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z294,Z4167,Z294,Z294⟩,⟨(R Z1196 u88 88),Z5096,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6842,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u124 Z3035 124)⟩,⟨⟨Z506,(R (R Z4441 u42 42) u106 106),Z506,Z506⟩,⟨Z1403,Z5248,Z1403,Z1403⟩,⟨(R u45 Z2298 45),(R (R Z7336 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3451⟩,⟨⟨(R Z614 u80 80),(R (R Z4777 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5466 u42 42) u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4822,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5536,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z172,Z4032,Z172,Z172⟩,⟨(R u29 Z1056 29),Z4985,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1860,Z6758,Z1860,Z1860⟩,(R u103 Z2832 103)⟩,⟨⟨Z343,Z4238,Z343,Z343⟩,⟨Z1309,Z5132,Z1309,Z1309⟩,⟨Z2189,(R (R Z6940 u16 16) u80 80),Z2189,Z2189⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z543,(R (R Z4563 u42 42) u106 106),Z543,Z543⟩,⟨Z1442,(R Z5321 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z4904,Z883,Z883⟩,⟨(R u102 Z1750 102),Z5602,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2649 u60 60),(R (R Z7668 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4093 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),(R (R Z5036 u42 42) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 Z1969 102),(R (R Z6786 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u128 Z2877 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4294 u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,(R Z5194 u84 84),Z1347,Z1347⟩,⟨Z2230,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2230,Z2230⟩,Z3325⟩,⟨⟨Z562,Z4675,Z562,Z562⟩,⟨(R u93 Z1484 93),(R (R (R Z5366 u42 42) u84 84) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u128 Z2478 128),(R (R Z7436 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3852,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z944,Z4927,Z944,Z944⟩,⟨Z1811,(R (R Z5688 u42 42) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2714 113),Z7742,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4136,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,(R Z5074 u84 84),Z1167,Z1167⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z6821 u24 24) u88 88),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z465,Z4381,Z465,Z465⟩,⟨Z1375,Z5225,Z1375,Z1375⟩,⟨(R Z2267 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3394⟩,⟨⟨(R Z588 u16 16),Z4755,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5427,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2514 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4955,Z993,Z993⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,(R u102 Z2779 102)⟩,⟨⟨Z308,(R Z4190 u84 84),Z308,Z308⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z6850,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R Z510 u106 106),Z4452,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1409,Z5254,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨Z671,(R Z4786 u84 84),Z671,Z671⟩,⟨(R u29 Z1567 29),Z5494,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z7515,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z4831 u42 42) u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5566 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z4055,Z182,Z182⟩,⟨(R u93 Z1076 93),(R (R Z4995 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1866,Z6769,Z1866,Z1866⟩,Z2843⟩,⟨⟨Z347,(R Z4258 u84 84),Z347,Z347⟩,⟨Z1317,Z5142,Z1317,Z1317⟩,⟨Z2198,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2198,Z2198⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z547,Z4572,Z547,Z547⟩,⟨(R u124 Z1449 124),(R Z5330 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2421 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4908,Z927,Z927⟩,⟨(R Z1762 u106 106),Z5613,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2654 u60 60),(R (R Z7674 u24 24) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z249,Z4097,Z249,Z249⟩,⟨Z1128,Z5043,Z1128,Z1128⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6793,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4314,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1355,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1355,Z1355⟩,⟨Z2237,(R (R Z7203 u24 24) u88 88),Z2237,Z2237⟩,Z3331⟩,⟨⟨Z567,(R Z4735 u84 84),Z567,Z567⟩,⟨(R u93 Z1490 93),(R Z5378 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z958,Z4933,Z958,Z958⟩,⟨Z1820,Z5698,Z1820,Z1820⟩,⟨(R u62 Z2736 62),Z7771,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u102 Z286 102),Z4144,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1172 u24 24),(R Z5082 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,Z6829,Z2030,Z2030⟩,(R u63 Z3016 63)⟩,⟨⟨(R Z483 u42 42),Z4397,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1382,Z5231,Z1382,Z1382⟩,⟨(R u124 Z2276 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3412⟩,⟨⟨Z595,(R (R Z4761 u42 42) u106 106),Z595,Z595⟩,⟨(R u93 Z1529 93),Z5439,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z4962,Z1003,Z1003⟩,⟨Z1836,Z5853,Z1836,Z1836⟩,(R u63 Z2792 63)⟩,⟨⟨Z328,Z4200,Z328,Z328⟩,⟨(R u29 Z1261 29),Z5109,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2066 103),Z6857,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u124 Z3088 124)⟩,⟨⟨Z518,(R (R Z4487 u42 42) u106 106),Z518,Z518⟩,⟨Z1413,(R (R Z5270 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z7354,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R Z4792 u42 42) u84 84) u106 106),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5510,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4849,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4061,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1091,(R (R Z5005 u42 42) u106 106),Z1091,Z1091⟩,⟨Z1870,Z6773,Z1870,Z1870⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z360,(R Z4270 u84 84),Z360,Z360⟩,⟨Z1323,Z5153,Z1323,Z1323⟩,⟨Z2209,(R (R Z7107 u24 24) u88 88),Z2209,Z2209⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z554,(R (R Z4652 u42 42) u106 106),Z554,Z554⟩,⟨(R u124 Z1458 124),(R Z5341 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3542⟩⟩,⟨⟨⟨Z61,Z3830,Z61,Z61⟩,⟨(R Z931 u84 84),Z4915,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1791 u39 39),Z5638,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2668 124),(R (R Z7683 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z264,Z4108,Z264,Z264⟩,⟨(R Z1143 u88 88),Z5059,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2010 103),Z6800,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z434 65),Z4332,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨Z2241,(R (R Z7232 u24 24) u88 88),Z2241,Z2241⟩,Z3339⟩,⟨⟨Z574,Z4741,Z574,Z574⟩,⟨(R u29 Z1501 29),(R Z5403 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z981,(R Z4941 u84 84),Z981,Z981⟩,⟨Z1824,(R (R Z5733 u42 42) u106 106),Z1824,Z1824⟩,⟨(R u62 Z2752 62),Z7782,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z290,(R (R Z4162 u42 42) u106 106),Z290,Z290⟩,⟨Z1192,Z5089,Z1192,Z1192⟩,⟨Z2050,Z6833,Z2050,Z2050⟩,(R u124 Z3028 124)⟩,⟨⟨Z496,Z4408,Z496,Z496⟩,⟨Z1386,Z5241,Z1386,Z1386⟩,⟨(R u124 Z2287 124),(R (R Z7320 u24 24) u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3427⟩,⟨⟨Z606,Z4770,Z606,Z606⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z7494,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3689⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,⟨(R Z1010 u24 24),(R (R Z4972 u42 42) u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1844,(R (R Z6736 u24 24) u88 88),Z1844,Z1844⟩,(R u63 Z2805 63)⟩,⟨⟨Z332,Z4216,Z332,Z332⟩,⟨(R u93 Z1281 93),Z5116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2071 102),Z6864,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3092 124)⟩,⟨⟨Z525,(R (R Z4525 u42 42) u106 106),Z525,Z525⟩,⟨Z1418,(R (R Z5293 u42 42) u106 106),Z1418,Z1418⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3489⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4800,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5516,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z4814,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5527,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z7633 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z165,(R (R Z4022 u42 42) u106 106),Z165,Z165⟩,⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6755,Z1854,Z1854⟩,Z2820⟩,⟨⟨Z340,Z4231,Z340,Z340⟩,⟨(R u93 Z1299 93),Z5123,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3098 124)⟩,⟨⟨Z539,Z4534,Z539,Z539⟩,⟨Z1427,(R Z5315 u84 84),Z1427,Z1427⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7404 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4883 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1735 u38 38),Z5594,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2626,(R (R Z7662 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z200 1),Z4080,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u102 Z1966 102),(R (R Z6783 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u128 Z2868 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4288 u42 42) u84 84) u106 106),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1344,Z5179,Z1344,Z1344⟩,⟨Z2222,Z7177,Z2222,Z2222⟩,Z3318⟩,⟨⟨Z559,(R (R Z4658 u42 42) u106 106),Z559,Z559⟩,⟨(R u29 Z1474 29),(R Z5352 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u128 Z2469 128),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z4924,Z941,Z941⟩,⟨Z1800,(R (R Z5665 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2693 49),Z7734,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z276,Z4129,Z276,Z276⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R (R Z6818 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R Z455 u77 77),Z4350,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R (R Z2263 u42 42) u60 60),Z7266,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,Z3385⟩,⟨⟨Z585,(R Z4752 u84 84),Z585,Z585⟩,⟨(R u29 Z1506 29),(R (R Z5424 u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z4952,Z988,Z988⟩,⟨Z1829,(R (R Z5768 u42 42) u106 106),Z1829,Z1829⟩,⟨(R u102 Z2772 102),Z7806,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨(R Z1197 u88 88),Z5097,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6843,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,Z3041⟩,⟨⟨(R Z507 u106 106),(R (R Z4442 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1406,(R (R Z5251 u42 42) u106 106),Z1406,Z1406⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7337 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3452⟩,⟨⟨Z615,Z4780,Z615,Z615⟩,⟨(R u29 Z1564 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z750 u13 13),Z4826,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u128 Z1639 128),Z5537,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2590 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z174,Z4036,Z174,Z174⟩,⟨(R u29 Z1057 29),Z4986,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,(R (R Z6764 u16 16) u80 80),Z1863,Z1863⟩,(R Z2835 u127 127)⟩,⟨⟨(R u103 Z344 103),Z4240,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1311,Z5133,Z1311,Z1311⟩,⟨Z2192,(R (R Z6941 u16 16) u80 80),Z2192,Z2192⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z544,(R (R Z4564 u42 42) u106 106),Z544,Z544⟩,⟨(R u124 Z1443 124),(R Z5322 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,(R Z4905 u84 84),Z894,Z894⟩,⟨(R u102 Z1751 102),Z5603,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2651,(R (R Z7670 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4094 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1119 u24 24),(R (R Z5037 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1970 102),(R (R Z6787 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z401 u80 80),(R Z4296 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,(R Z5195 u84 84),Z1350,Z1350⟩,⟨Z2234,(R (R Z7191 u16 16) u80 80),Z2234,Z2234⟩,Z3326⟩,⟨⟨Z563,Z4677,Z563,Z563⟩,⟨(R u93 Z1485 93),(R Z5367 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2483 u80 80),(R (R Z7437 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z953,(R (R Z4930 u42 42) u106 106),Z953,Z953⟩,⟨Z1815,(R (R Z5689 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2720 113),Z7748,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4137,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1169 u24 24),(R Z5077 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z6822 u24 24) u88 88),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z2999⟩,⟨⟨Z470,Z4384,Z470,Z470⟩,⟨Z1376,(R (R Z5228 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2273,(R (R Z7298 u16 16) u80 80),Z2273,Z2273⟩,Z3395⟩,⟨⟨(R Z590 u16 16),Z4756,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5432,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,(R (R Z4959 u42 42) u106 106),Z997,Z997⟩,⟨Z1833,(R (R Z5838 u42 42) u106 106),Z1833,Z1833⟩,(R Z2782 u126 126)⟩,⟨⟨Z314,(R Z4192 u84 84),Z314,Z314⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨(R u103 Z2062 103),Z6851,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R Z511 u106 106),Z4454,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1410,(R (R Z5261 u42 42) u106 106),Z1410,Z1410⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),Z7344,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125)⟩,Z3460⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4787 u84 84),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5495,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2550 113),Z7516,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4834,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5567 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z4056,Z185,Z185⟩,⟨(R u93 Z1077 93),Z4996,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z6770,Z1867,Z1867⟩,Z2846⟩,⟨⟨Z353,(R Z4262 u84 84),Z353,Z353⟩,⟨Z1318,Z5143,Z1318,Z1318⟩,⟨Z2199,(R (R Z7071 u16 16) u80 80),Z2199,Z2199⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z548,Z4576,Z548,Z548⟩,⟨Z1451,(R (R (R Z5333 u42 42) u84 84) u106 106),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z4909,Z928,Z928⟩,⟨(R Z1786 u39 39),(R (R Z5632 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2659 124),(R (R Z7676 u24 24) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z255,Z4099,Z255,Z255⟩,⟨Z1139,Z5047,Z1139,Z1139⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6794 u24 24) u88 88),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4318,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1356,(R Z5202 u84 84),Z1356,Z1356⟩,⟨Z2238,(R (R Z7215 u24 24) u88 88),Z2238,Z2238⟩,Z3333⟩,⟨⟨Z568,Z4737,Z568,Z568⟩,⟨(R u93 Z1493 93),(R (R (R Z5397 u42 42) u84 84) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,(R Z4937 u84 84),Z960,Z960⟩,⟨Z1821,(R (R Z5710 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u62 Z2743 62),Z7774,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z287,Z4148,Z287,Z287⟩,⟨(R Z1173 u24 24),(R Z5083 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2047,Z6830,Z2047,Z2047⟩,(R u63 Z3017 63)⟩,⟨⟨Z486,Z4400,Z486,Z486⟩,⟨Z1383,Z5236,Z1383,Z1383⟩,⟨Z2277,(R (R Z7303 u16 16) u80 80),Z2277,Z2277⟩,Z3417⟩,⟨⟨Z599,Z4764,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z4966,Z1004,Z1004⟩,⟨Z1837,(R (R Z6716 u16 16) u80 80),Z1837,Z1837⟩,Z2794⟩,⟨⟨Z329,Z4208,Z329,Z329⟩,⟨(R u29 Z1266 29),Z5110,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u102 Z2067 102),Z6858,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z519,(R (R Z4488 u42 42) u106 106),Z519,Z519⟩,⟨Z1414,Z5272,Z1414,Z1414⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7356,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3465⟩,⟨⟨(R Z696 u13 13),(R Z4793 u84 84),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1582 93),Z5511,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4852 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5577,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4065,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6779 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z366,(R Z4272 u84 84),Z366,Z366⟩,⟨Z1327,(R (R Z5172 u42 42) u106 106),Z1327,Z1327⟩,⟨Z2211,(R (R Z7110 u24 24) u88 88),Z2211,Z2211⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z555,(R (R Z4654 u42 42) u106 106),Z555,Z555⟩,⟨(R Z1460 u84 84),(R (R (R Z5345 u42 42) u84 84) u106 106),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z932 u84 84),Z4916,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1796 103),Z5639,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2671 124),Z7689,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4123,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2011 103),(R (R Z6806 u24 24) u88 88),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z440 65),(R (R Z4341 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨Z2242,Z7240,Z2242,Z2242⟩,Z3359⟩,⟨⟨Z575,(R (R Z4744 u42 42) u106 106),Z575,Z575⟩,⟨(R u29 Z1502 29),(R Z5404 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),(R Z4942 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,(R (R Z5734 u42 42) u106 106),Z1825,Z1825⟩,⟨(R Z2757 u38 38),Z7785,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4163 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨(R (R Z2053 u38 38) u39 39),Z6839,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z497,Z4425,Z497,Z497⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨(R u124 Z2288 124),(R (R Z7332 u24 24) u88 88),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3430⟩,⟨⟨Z611,Z4771,Z611,Z611⟩,⟨(R u29 Z1554 29),(R (R Z5457 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z7495,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,⟨(R Z1011 u24 24),Z4973,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1846,Z6748,Z1846,Z1846⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z333 103),(R (R Z4225 u42 42) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2072 102),Z6869,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u124 Z3094 124)⟩,⟨⟨Z529,(R (R Z4526 u42 42) u106 106),Z529,Z529⟩,⟨Z1419,(R (R Z5294 u42 42) u106 106),Z1419,Z1419⟩,⟨Z2382,(R (R Z7400 u16 16) u80 80),Z2382,Z2382⟩,Z3493⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4802,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1604 u127 127),Z5517,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2574,(R (R Z7575 u24 24) u88 88),Z2574,Z2574⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34422 ok34422)
