import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 1044949472289554446) (lf 57349)) (node (lf 15637880997) (lf 94560953008144) (lf 15637880997) (lf 15637880997)) (node (lf 127008023060679) (lf 9298113871936450363438) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 1130537656418992142) (lf 7047274567) (lf 7047274567))) (node (node (lf 7305658333200028598407) (lf 3457359) (lf 936856485638996004) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 638992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 116560447045686) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1130511269750145062) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225005488064806924) (lf 89620801110032) (lf 1107999870830952518) (lf 1225005488064806924)) (node (lf 105015777091751) (lf 639004) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 14227767374) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 1062958374113345606) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478020865789331144716) (lf 900815587817930787) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1044920334828765192) (lf 16980353229) (lf 16980353229)) (node (lf 8389533761) (lf 1098992667415445512) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1335435) (lf 3506479) (lf 8560117993903508357140) (lf 1335435)) (node (lf 15772016811) (lf 783720896249823248) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 819754096281436212) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 138002669142036) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 936857585284857894) (lf 7453250302387237781643)) (node (lf 11216124835161333661712) (lf 1134993975837704220) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12322920480632667160590) (lf 109964048269376) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 61030076637231) (lf 107762541953072) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5704491029) (lf 548880) (lf 5704491029) (lf 5704491029)) (node (lf 66524279136309) (lf 8855211861385427648542) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 131955623329876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 135253890130038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 105564659515436) (lf 4228309039) (lf 4228309039)) (node (lf 1843409) (lf 738675560435449868) (lf 1843409) (lf 1843409)) (node (lf 3350935) (lf 8707538819708075819020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9076897043945958047764) (lf 9463472261)) (node (lf 103915460010125) (lf 11677319184) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 112162266251316) (lf 14027399305) (lf 14027399305)) (node (lf 15638241481) (lf 1130512368188047382) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 3309929) (lf 1062958370958917680) (lf 112159649513604)) (node (lf 64324987297813) (lf 819754091852234780) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 9298239982621621616704) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 1130511270958104632) (lf 7584211049) (lf 7584211049))) (node (node (lf 30238650327059) (lf 138549404860444) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 9297978755151535980574) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 85221278965768) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 1130538762238869612) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348923200854310916) (lf 13690830915) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 963864886311043116) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130531059214909452) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1044949472826425366) (lf 1543626759)) (node (lf 25841409253391) (lf 105558351282192) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 864791192066850870) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478765) (lf 891802896575283236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 9076861034940148318264) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 954868679756480540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 138551887888456) (lf 14295916741) (lf 14295916741)) (node (lf 132507124957392) (lf 138002669535300) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3825393685) (lf 878300894926897196) (lf 3825393685) (lf 3825393685)) (node (lf 1564843) (lf 963857189729648670) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130484879457419272) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 9076473698983914684424) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 8264961095818015064110) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 85221681004558) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 9076861010750892507148) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 1107999867072856078) (lf 548871)) (node (lf 127555698213028) (lf 109955994845200) (lf 127555698213028) (lf 127555698213028)) (node (lf 8486466154191170060422) (lf 123156980039726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 738675560972320788) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004103) (lf 3424597) (lf 1044949473765949476) (lf 13490004103)) (node (lf 62125695688749) (lf 14362001424) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 117659958689846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 138002669289510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 95668450738192) (lf 1062977069367787624) (lf 1543675923)) (node (lf 135802102669463) (lf 14227767324) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248573974) (lf 1135039055815114830) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434676557187077582389332) (lf 1098987171132375110) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127663780156267462668) (lf 918841538044854318) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 98967589650476) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1071941932593037320) (lf 6510338079) (lf 6510338079)) (node (lf 8120967233) (lf 6789041407241773760524) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 9002893894868871446548) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 918828887084204048) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 7822284277342989189172) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1098963531162615828) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42332338626571) (lf 3408225) (lf 1062963872409681958) (lf 42332338626571)) (node (lf 12282405043) (lf 864785690750451740) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 963875879145553984) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 13959913520) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 98966046916740) (lf 107214061027356) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 95668115193886) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 123159664394326) (lf 15101239497) (lf 15101239497)) (node (lf 66528440148023) (lf 1071984265065775208) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15033958558) (lf 12215148598) (lf 15033958558) (lf 15033958558)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 85221546786828) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 936838891842076684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 8560036930209727168534) (lf 10000375941)) (node (lf 846771849111306380) (lf 918833285130780688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 8265096207105371308084) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1044920335768289302) (lf 7449976939) (lf 7449976939))) (node (node (lf 112161729912964) (lf 3244397) (lf 130855843250224) (lf 112161729912964)) (node (lf 93091568025198314593222676) (lf 954862082686615580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 138551351017536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 138002669436984) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171532435) (lf 1597468) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 109961766567966) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 90170356359204) (lf 1810643) (lf 1810643)) (node (lf 8121147497) (lf 1130538762373087342) (lf 8121147497) (lf 8121147497))) (node (node (lf 11611185285) (lf 1597518) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 1080958476622889004) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130534357749841932) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 936856484028383244) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3408201) (lf 8707908120375079010326) (lf 4764917767)) (node (lf 91277957880799342247591950) (lf 918844280247222288) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601103884) (lf 900819989085880374) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792233005) (lf 114360216150052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 3187075) (lf 1062963874422947908) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 1135012667535654940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804037) (lf 9298113888429124780108) (lf 14832804037) (lf 14832804037)) (node (lf 16577896691) (lf 1130533261996294212) (lf 16577896691) (lf 16577896691))) (node (node (lf 153933104447496) (lf 918841537910636588) (lf 153933104447496) (lf 153933104447496)) (node (lf 1466523) (lf 1134993975838441502) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 747682759421771784) (lf 6510321693) (lf 6510321693)) (node (lf 8389566557) (lf 936839991085285384) (lf 8389566557) (lf 8389566557))) (node (node (lf 15503646887) (lf 1135039055815114819) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 7822284274044454305838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 882790748645785614) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 7305586271203111387150) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 936838892378947604) (lf 1204357)) (node (lf 127555698196616) (lf 138546786828304) (lf 127555698196616) (lf 127555698196616)) (node (lf 40136939708425) (lf 1135002771931463726) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 137998641790996) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3408215) (lf 1107999868549251108) (lf 1006739467)) (node (lf 35737416605713) (lf 138546787581968) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 1080963974181027894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 1130533259983028262) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 112163272884240) (lf 1108015264664830060) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 131949449314332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038151) (lf 16912449614) (lf 14967038151) (lf 14967038151)) (node (lf 139104664576181) (lf 127557308735592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 11678277678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 819749698234925100) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1107970729612066824) (lf 15101321431) (lf 15101321431)) (node (lf 1729450434148171840) (lf 6789068428839538032652) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 1071971070456479764) (lf 2483101701)) (node (lf 59926672416781) (lf 1135001672419213328) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004680) (lf 747682760361295894) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217707533) (lf 3539297) (lf 9076861025044543668262) (lf 42334217707533)) (node (lf 16308953267) (lf 1008900880973791260) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 954868682172563520) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 129752774836272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 116560313360516) (lf 112155286855708) (lf 116560313360516) (lf 116560313360516)) (node (lf 11511308769138242404404) (lf 9297969747952281223198) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15034138824) (lf 1080987063925211232) (lf 15034138824) (lf 15034138824)) (node (lf 13798700558169410289718) (lf 1108013062084804712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 112161729380396) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130504670935449612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 891789696731316236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 936849887629606934) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 12080021520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 117659824472116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1098963531296833558) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270727) (lf 3285391) (lf 936856486981173304) (lf 43431850270727)) (node (lf 103916265447589) (lf 864791188308672540) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045637) (lf 9298122893429356281928) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 1071957876786708536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782210711) (lf 810737553727979550) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007659) (lf 9298077834343338311710) (lf 1007659) (lf 1007659)) (node (lf 2056415) (lf 16846028827) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 936825697433911304) (lf 8121131065) (lf 8121131065))) (node (node (lf 15369281669) (lf 1135023665269669972) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 11543707692) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130538755796418572) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8707754992490189996044) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 9076897045045469675542) (lf 11208302727)) (node (lf 131403384971431) (lf 13422362640) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 918834387595395126) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 1130533259848810532) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95668115988614) (lf 3506557) (lf 8707908145663846449220) (lf 95668115988614)) (node (lf 31339772698647) (lf 954875276826345500) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295802005) (lf 8855446073854818779212) (lf 14295802005) (lf 14295802005)) (node (lf 16577880243) (lf 1130537660042870852) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 1008900885470511148) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 7822203208151649861676) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 828747552714588168) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 8781478916191355863048) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322024707295297670) (lf 138549404860536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 8855337970971087274030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 114359612325902) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 936839991487938574) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 114359141793812) (lf 1204359)) (node (lf 11745468587) (lf 900806791724777488) (lf 11745468587) (lf 11745468587)) (node (lf 1477220814650114056) (lf 7527091336166825705524) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577847527) (lf 1130511268542185492) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3359067) (lf 114360349753382) (lf 13624254603)) (node (lf 11215908654132681342992) (lf 810734797835190300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232104501263) (lf 138550679928886) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298226494919463764140) (lf 1107976778201088038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 131948912074768) (lf 9076897090125446414440) (lf 1220629)) (node (lf 9076653868811560468630) (lf 983068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430036119) (lf 8855446078252865290324) (lf 14430036119) (lf 14430036119)) (node (lf 139104664330421) (lf 130855843618926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095703) (lf 1080962877555081268) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 7896071249239915102252) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 698139315498287116) (lf 193520556818524) (lf 193520556818524)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 9003056024455457079316) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 95662746484752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 109963242962996) (lf 15638012101) (lf 15638012101)) (node (lf 16175145191) (lf 1130504671606538262) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098436) (lf 3178857) (lf 1107986671322202160) (lf 81000834017453136398098436)) (node (lf 29140480991253) (lf 11543085084) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 117660629778496) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 134150821412912) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 117653516083228) (lf 5838659603) (lf 5838659603)) (node (lf 12953526453) (lf 7822239229252087496734) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1135039055815180400) (lf 761931) (lf 761931)) (node (lf 135805928259766) (lf 1130537662727225452) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1466531) (lf 1135017065582231619) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 954857687056285740) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1130512367516958732) (lf 1876163) (lf 1876163)) (node (lf 3391755) (lf 1107962482066325516) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 936857584211116054) (lf 1006706695)) (node (lf 26941189349391) (lf 100063611633680) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 131953475846196) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 90170355744804) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603750411) (lf 3195253) (lf 1062963873617641528) (lf 25840603750411)) (node (lf 134702591025317) (lf 100063611633692) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 9298239987019668127816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1085498367919587536) (lf 1130538758749208632) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870385950048390) (lf 10603749406) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 954849990474891294) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 698134917183275016) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 936830095480487944) (lf 1024123) (lf 1024123))) (node (node (lf 10846928735012479320070) (lf 14228676692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 98967723868206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 1130485979371716622) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 1098992667683880972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 114360215535652) (lf 13355835527)) (node (lf 131404458745999) (lf 1135019264605519888) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 8265096208204882935862) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 91269867372582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 3244417) (lf 1044949476047650886) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 112158239719452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 13691191372) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 114362498113606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221195) (lf 11544059948) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 95669054717996) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 891797947497889800) (lf 15101305037) (lf 15101305037)) (node (lf 8389599345) (lf 8781541966586139164680) (lf 8389599345) (lf 8389599345))) (node (node (lf 12416508041) (lf 16912769148) (lf 12416508041) (lf 12416508041)) (node (lf 56630687948871) (lf 95665565319214) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 1062934733740933134) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 936856484162600974) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1062963870799069198) (lf 90117)) (node (lf 15637717129) (lf 98959536390160) (lf 15637717129) (lf 15637717129)) (node (lf 1035945575462789314) (lf 116559910174766) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1130538755930636302) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122313) (lf 3539279) (lf 8707745998485074772004) (lf 1122313)) (node (lf 1071961176664227982) (lf 116556286296080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 8855401025763917086774) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 891803996086911014) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225005488064806920) (lf 94568939094032) (lf 9003056051943247773766) (lf 1225005488064806920)) (node (lf 105015777091735) (lf 1080980466318344220) (lf 105015777091735) (lf 105015777091735)) (node (lf 12617996332616565440534) (lf 14362001486) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528305913909) (lf 1130533262130511942) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164980977407000588) (lf 900815593925050414) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107765) (lf 8855247897879028072492) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471756) (lf 1130531058946473992) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8389402689) (lf 1107999866670202888) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1597579) (lf 3178801) (lf 9002839851673342902292) (lf 1597579)) (node (lf 8633859947400709554314) (lf 810742494416699408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 100067638165556) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1044920335634071572) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3539291) (lf 8560181054193896308774) (lf 1155085)) (node (lf 1466419) (lf 10603446300) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 7896125303430559924288) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110620845065368920025317422) (lf 138001863180336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704687637) (lf 1597456) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 9297933719155262193694) (lf 4362543159) (lf 4362543159)) (node (lf 15101255893) (lf 1135023662652391508) (lf 15101255893) (lf 15101255893)) (node (lf 9298262528114529304756) (lf 138005219770486) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15101075615) (lf 12080144436) (lf 15101075615) (lf 15101075615)) (node (lf 4228309023) (lf 7527172396562072010796) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1130493675819008012) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 9076473701182937939980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 936838892513165334) (lf 10000343173)) (node (lf 130304812884133) (lf 819754091852234768) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 1008905279020580916) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 114359275839510) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 3342697) (lf 1107994367903711280) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 864790088797028380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 131954281152576) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 891813891691561016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832446984211) (lf 138546787147804) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 100066161770526) (lf 499739) (lf 499739)) (node (lf 680011) (lf 85221547401228) (lf 680011) (lf 680011)) (node (lf 8121147509) (lf 1099009161364930670) (lf 8121147509) (lf 8121147509))) (node (node (lf 10773348927598900822020) (lf 13691805772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1062934733606715404) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 8781478918390379118604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1062963871335940118) (lf 2617368583)) (node (lf 34637770711055) (lf 1080969471201902608) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 9298023804341949300790) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930637) (lf 1130512369127571492) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81605370723245044522893318) (lf 3277175) (lf 936857587298123844) (lf 81605370723245044522893318)) (node (lf 9002857885867424759956) (lf 963875879145439260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416787) (lf 13690847308) (lf 16443416787) (lf 16443416787)) (node (lf 132506990739664) (lf 1044942876092203076) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 3825393673) (lf 900814488306475052) (lf 3825393673) (lf 3825393673)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 698140414741495816) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 7305649318299359805448) (lf 2056427) (lf 2056427))) (node (node (lf 12282355879) (lf 15033983072) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 819750797746552878) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 137998239137806) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 936830095883141134) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 9076861011850404134926) (lf 77978150488493595035746308)) (node (lf 127554490237064) (lf 116553869918224) (lf 127554490237064) (lf 127554490237064)) (node (lf 1035945575395639430) (lf 1080959576134516782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 747682760227078164) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3473749) (lf 1062963872275464228) (lf 13490004101)) (node (lf 35737416622097) (lf 15033171984) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 8855446061760190873654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1044926383417786406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 82814444134824463330082835) (lf 107214061027344) (lf 1099005866386817128) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 117655797940252) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134471) (lf 16107044942) (lf 14430134471) (lf 14430134471)) (node (lf 112434676557187077582389300) (lf 1130537660177088582) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1302559) (lf 1080959579020197934) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 7084369473998944649260) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376054863) (lf 1130534357481406472) (lf 6376054863) (lf 6376054863)) (node (lf 7584096321) (lf 936826797213990924) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1089541) (lf 3391797) (lf 936857584076898324) (lf 1089541)) (node (lf 26941055082509) (lf 954857684640038928) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 7896071253637961613364) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820872) (lf 1130537656821645332) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42333143932939) (lf 3440993) (lf 1071971071664439334) (lf 42333143932939)) (node (lf 12148170899) (lf 900814488306286620) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 105561169969216) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 16846028848) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116558232961156) (lf 98966985670684) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023605) (lf 6715425577628246376478) (lf 66524816023605) (lf 66524816023605)) (node (lf 123159665344712) (lf 131955757547606) (lf 123159665344712) (lf 123159665344712)) (node (lf 65428660084791) (lf 1130534363923857512) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15033958558) (lf 13087719478) (lf 15033958558) (lf 15033958558)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 76974068727820) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 9002749775282748817420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 828744798566744086) (lf 11074117765)) (node (lf 1062952877763674276) (lf 954862082686615568) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 954862085102796852) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 1130531059885998102) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3309933) (lf 134154378182704) (lf 1171471)) (node (lf 101716973740197) (lf 98964099989532) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 112163608428616) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 1044936279022436408) (lf 7584194609) (lf 7584194609))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 7896125284738862252062) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 137999849668635) (lf 1810635) (lf 1810635)) (node (lf 8121147449) (lf 1108019659154571380) (lf 8121147449) (lf 8121147449))) (node (node (lf 15369347237) (lf 963886874261880899) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 9298239971626505338924) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1098963530625744908) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 8707745985290935238668) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 9003056025554968707094) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 109956397858832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 109963377180726) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630956) (lf 138002669273124) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86871016292486) (lf 3219847) (lf 1071971073677705284) (lf 86871016292486)) (node (lf 1499191) (lf 12885426204) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 116561923440716) (lf 16443482325) (lf 16443482325)) (node (lf 16443662547) (lf 1071964473856475204) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386165268) (lf 94568939372588) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056371) (lf 10604183582) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1130494775062216712) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 114358336487432) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503515783) (lf 16107462768) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 7896071250339426730030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1130511268139532302) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 936831195394785294) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 9002749779680795328532) (lf 1335429)) (node (lf 1400875) (lf 229392) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 11677925422) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 828747553519894548) (lf 16577798375) (lf 16577798375))) (node (node (lf 80396297311661228071944203) (lf 3424599) (lf 8707908128071660404772) (lf 80396297311661228071944203)) (node (lf 62126769446957) (lf 983056) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197556295) (lf 131953610063926) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 1071947981182058534) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 116553870237712) (lf 1108016364176457838) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1135039055815114780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716439) (lf 8855401042256591503444) (lf 16577716439) (lf 16577716439)) (node (lf 134706483601589) (lf 138004280246376) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 13087653934) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130538755527983112) (lf 15101321375) (lf 15101321375)) (node (lf 1729448235124916288) (lf 7231790286609372577804) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 1098992668220751892) (lf 4630585349)) (node (lf 59926403915789) (lf 11543085072) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 105565196386356) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605860044872) (lf 1130494776001740822) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217805837) (lf 3162467) (lf 114361557778480) (lf 42334217805837)) (node (lf 16308920467) (lf 1080958476085461020) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430988) (lf 9298113881832055013440) (lf 131956429430988) (lf 131956429430988)) (node (lf 131957436268718) (lf 138004547862576) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1237015) (lf 112163272884252) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 98966650126366) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034122440) (lf 131956428636256) (lf 15034122440) (lf 15034122440)) (node (lf 135805995245751) (lf 1130538761970434152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 918844280247222339) (lf 1351843) (lf 1351843)) (node (lf 864796144030826654) (lf 1008900880974069804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 882790748511567884) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 114358604922892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 9076626829067826954262) (lf 13221798021)) (node (lf 1062952877763625100) (lf 864791188308672528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 8855446060660679245876) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1130537656955863062) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 3342703) (lf 8707746009480191049784) (lf 25840603766799)) (node (lf 103916265447573) (lf 918834384642424860) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 117661166649416) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107217) (lf 1130534360702631992) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819742003734659206) (lf 819744752982736926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 112160789856286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 129752774959212) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 8707493781512778776584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125906229502117) (lf 1135023662652096579) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 138550008840236) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 698139315632504846) (lf 7315726437) (lf 7315726437)) (node (lf 3358995) (lf 9002902897670079692812) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 936839992964333604) (lf 13355786375)) (node (lf 131403384971407) (lf 1008918473160097808) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 112162400469046) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1071946881670430756) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 3539325) (lf 9076843027138708570180) (lf 783713206178758790)) (node (lf 65424767508519) (lf 963882476215304220) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416725) (lf 123158993305676) (lf 16443416725) (lf 16443416725)) (node (lf 16309182643) (lf 1107993270875504708) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 1080971124496269356) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 7895990184446622285868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1130504670667014152) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054572732) (lf 936856483759947784) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416508069) (lf 1335416) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 138002669092878) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 114358739140622) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1098959680723877908) (lf 1335431)) (node (lf 11611234443) (lf 918821190502694928) (lf 11611234443) (lf 11611234443)) (node (lf 1477237857281687560) (lf 7822239241346715402292) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911047) (lf 891797948303196180) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3391835) (lf 936849888703348774) (lf 11476787339)) (node (lf 11216124835161333678124) (lf 819741997224149020) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028197523471) (lf 7896107289032050409536) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 1130538757541249062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1946329107) (lf 10939727888) (lf 9076870070726705397868) (lf 1946329107)) (node (lf 1515577) (lf 16912449564) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 123159530176596) (lf 16577650839) (lf 16577650839)) (node (lf 1135041812513980628) (lf 138004682899566) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14966579351) (lf 1080962874132160564) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 1130484879725854732) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 9002677717688710758412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 9076843000750429503508) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 1008901980485435408) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490495625) (lf 7822338320538517733428) (lf 13490495625) (lf 13490495625)) (node (lf 15638257865) (lf 882790749182656534) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3211625) (lf 114362363183152) (lf 112711552835723)) (node (lf 31339638464533) (lf 1008901980485435420) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 1008911877701107776) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946281) (lf 138005084799024) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 131948912074780) (lf 3691241495) (lf 3691241495)) (node (lf 105565532897460) (lf 8264961087021922041886) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007709) (lf 16107110512) (lf 1007709) (lf 1007709)) (node (lf 135805928128694) (lf 1108015258624950299) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 9298113870836938735660) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 114359612309516) (lf 1876131) (lf 1876131)) (node (lf 3490059) (lf 7305739392490930634764) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 8560181045397803286550) (lf 1543577607)) (node (lf 26941189316623) (lf 1135007169977434128) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 12080578612) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 137999715532836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863536651) (lf 3277173) (lf 1071971072872398904) (lf 43433863536651)) (node (lf 134702591025301) (lf 1135007169977434140) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 131954818023496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507124990184) (lf 891820488761327684) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870386419851398) (lf 783720904101576748) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548443) (lf 9298113863140357341214) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 698136016694919176) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 6124994647185017716744) (lf 1007731) (lf 1007731))) (node (node (lf 10847144912193109418018) (lf 14362001475) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 7084369475098456277038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 738675560569667598) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 1107999866938638348) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 1098968476816900132) (lf 11208417415)) (node (lf 855780147877691534) (lf 13690830864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510062301325) (lf 8855392018564662329398) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900154029) (lf 137999849750566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175837705) (lf 3277185) (lf 1062963874557165638) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 1135019264605519900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 138552156323916) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415221) (lf 138002669551686) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302683) (lf 11543273516) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 7084360466799689891884) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 1130512367248523272) (lf 16980386013) (lf 16980386013)) (node (lf 8389599329) (lf 1044949471886901256) (lf 8389599329) (lf 8389599329))) (node (node (lf 15637880999) (lf 16912449603) (lf 15637880999) (lf 15637880999)) (node (lf 98531217785703672605851654) (lf 11677581358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1071941932995690510) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8707745986390446866446) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 1071971070053826574) (lf 286725)) (node (lf 15637880969) (lf 100059182235664) (lf 15637880969) (lf 15637880969)) (node (lf 963880284776317062) (lf 117659421818926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 698140415546802196) (lf 7986864231) (lf 7986864231))) (node (node (lf 4899086345) (lf 3375445) (lf 936857585150640164) (lf 4899086345)) (node (lf 35737416622125) (lf 1135023662652096528) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 963870383869182006) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 1130512369261789222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225005488064790536) (lf 94562496643088) (lf 9076843028238220197958) (lf 1225005488064790536)) (node (lf 101717107859607) (lf 116556286296092) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 15033172046) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329300533) (lf 1071965573368102982) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606868) (lf 900815587818102830) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 810742498980167724) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1062934733338279944) (lf 6510338135) (lf 6510338135)) (node (lf 8121098337) (lf 8707908112678497615880) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1335443) (lf 3211569) (lf 936856484565254164) (lf 1335443)) (node (lf 1417261) (lf 819749693805658128) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 7527136372163099492404) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1130531059751780372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 3318163) (lf 9076689888258703278118) (lf 15944059559947)) (node (lf 3691421747) (lf 810742494416699420) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879339913230) (lf 918839885153534016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13503521126143666798638) (lf 108862053597232) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801187861) (lf 94568939094044) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 94568603549726) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430150857) (lf 14228062292) (lf 14430150857) (lf 14430150857)) (node (lf 1135041811574325428) (lf 1062977065811017832) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1573022) (lf 878307492667850806) (lf 1573022) (lf 1573022)) (node (lf 4228243487) (lf 109962706092076) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 747682759690207244) (lf 827459) (lf 827459)) (node (lf 3482023) (lf 6789140486433576091660) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3277117) (lf 7305658333195195957270) (lf 11074084997)) (node (lf 130303739076749) (lf 864790088797028368) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 98964100202548) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 114359612391446) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112161729912970) (lf 3506539) (lf 127557308317744) (lf 112161729912970)) (node (lf 93091568025198314593337380) (lf 900818886352863260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1135012667536113728) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 1130512370469748792) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832447049751) (lf 1335324) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 105563719991326) (lf 1007677) (lf 1007677)) (node (lf 1007691) (lf 85221681618958) (lf 1007691) (lf 1007691)) (node (lf 66528440393833) (lf 1130537662861443182) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414894044026257412) (lf 117653516173379) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 1008900882584829996) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130533258238197772) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 9002839847275296391180) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1098992668354969622) (lf 4764852231)) (node (lf 61026049777679) (lf 105561169854480) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153036) (lf 105565330604086) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930605) (lf 114360215437339) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3342711) (lf 8560181070686570725444) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 1080969471201902620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 8855392030659290234956) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 1130531062973005892) (lf 1990771) (lf 1990771))) (node (node (lf 3825377289) (lf 918828887084204067) (lf 3825377289) (lf 3825377289)) (node (lf 2056383) (lf 9298239963929923944478) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 936838891573641224) (lf 2072701) (lf 2072701))) (node (node (lf 11745419399) (lf 131949449314339) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 9297978763947629002798) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 828747553117241358) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 675618012652552206) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 936831195797438484) (lf 1106053)) (node (lf 1044936279761125512) (lf 123151744991248) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1130494775867523092) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960357789828) (lf 3539285) (lf 1071971071530221604) (lf 109960357789828)) (node (lf 62126769446959) (lf 1135039055815114768) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 1008906380142968886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1130531060959739942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 105564055535632) (lf 1108013065641574504) (lf 10134659219)) (node (lf 135801968320663) (lf 14362001436) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650899) (lf 138546787582030) (lf 16577650899) (lf 16577650899)) (node (lf 112434528969722038816768052) (lf 1107994370387132486) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 34636696838159) (lf 1080971124630487086) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1098963530357309448) (lf 6376054815) (lf 6376054815)) (node (lf 1729450434685173856) (lf 9076437672385918910476) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1044949472692207636) (lf 872488965)) (node (lf 59926672416805) (lf 1080958476085461008) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 8265006135112823734324) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044900) (lf 1130538756333289492) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957921293) (lf 3473761) (lf 1107999868683468838) (lf 24740957921293)) (node (lf 16308936883) (lf 918828887084204060) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 12885540928) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268774) (lf 127553751547952) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 116560313360530) (lf 107214463729692) (lf 116560313360530) (lf 116560313360530)) (node (lf 8120639541) (lf 7822230222052832739358) (lf 8120639541) (lf 8120639541)) (node (lf 15034138836) (lf 14362280022) (lf 15034138836) (lf 15034138836)) (node (lf 13798705064518622167094) (lf 1099005862830047336) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1835200) (lf 12886237248) (lf 1835200) (lf 1835200)) (node (lf 12819292335) (lf 918828890037256236) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 137998104920076) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 936839991353720844) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 114359276011542) (lf 13221601413)) (node (lf 1062944631225090188) (lf 98964099989520) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 9298113875234985246772) (lf 7181279307) (lf 7181279307)) (node (lf 109412288176133265261412394) (lf 1071941933532561430) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 25839664226315) (lf 3162479) (lf 135253889826864) (lf 25839664226315)) (node (lf 101716973740181) (lf 1135006070465789980) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 9298113886230101524552) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584161841) (lf 1130531062167699512) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488007) (lf 878296495940796446) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 8855355976573503766558) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 10402881584) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 1130538762775740532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12148056197) (lf 1080980466318344259) (lf 12148056197) (lf 12148056197)) (node (lf 1663171) (lf 131952938975276) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130537656284774412) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 936857583540027404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 9076843001849941131286) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 963880277192015888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 7896125297933001785398) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 1044925283906158628) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95667109314694) (lf 3416479) (lf 1098992671441977412) (lf 95667109314694)) (node (lf 65424767508531) (lf 954873077803057180) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832803989) (lf 963882478497087564) (lf 14832803989) (lf 14832803989)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))) (node (node (lf 153935386165256) (lf 107213927071788) (lf 153935386165256) (lf 153935386165256)) (node (lf 1400987) (lf 138549069316126) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 85221278351368) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 7305739390291907379208) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100617059360903) (lf 16107044931) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 8855301942174068244526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 891797947900542990) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 9076473702282449567758) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 936839991890591764) (lf 1597573)) (node (lf 3154485291) (lf 774706000279355408) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 138550143057966) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1130504671472320532) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3473751) (lf 9076861023945032040484) (lf 9597722763)) (node (lf 62125695672337) (lf 16912449552) (lf 62125695672337) (lf 62125695672337)) (node (lf 43435743043599) (lf 1135007169977974838) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 1130534359494672422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 123156241842192) (lf 1108019662711341172) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 16107044892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 963886876543598676) (lf 14967038103) (lf 14967038103)) (node (lf 139104664461525) (lf 129756331991148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 918841538447507508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111)) (node (lf 14167657960940944228416) (lf 936830095748923404) (lf 14167657960940944228416) (lf 14167657960940944228416)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1107999867475509268) (lf 1409392645)) (node (lf 90671650296583557193433100) (lf 864786790262095888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 7822320306140008218676) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860028488) (lf 85222217875478) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 80999653353768227677749252) (lf 3195235) (lf 1062950674377408560) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 94566053412892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430984) (lf 116561118134336) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957436235950) (lf 130852286480432) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2080563219) (lf 116559171977244) (lf 2080563219) (lf 2080563219)) (node (lf 12416639157) (lf 7379517371482252951582) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 15033368672) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 1071986464089030764) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 954873077803057219) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 11543363628) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1044912086343614476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 936856484699471894) (lf 7231862348606289805445)) (node (lf 1433647) (lf 900819985864507408) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1008905280631341108) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1130538756467507222) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 3457393) (lf 936857586492817464) (lf 43432789811215)) (node (lf 134702859493557) (lf 963870381587218460) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 123158724870216) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1130537659237564472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963857191810515078) (lf 1080953531370700830) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 86869472296990) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 130852286586990) (lf 1728715) (lf 1728715)) (node (lf 8121032761) (lf 936826796945555464) (lf 8121032761) (lf 8121032761))) (node (node (lf 8412526040113556504708) (lf 14228414548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 8264952088618760306734) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 1130484879860072462) (lf 7852597349) (lf 7852597349)) (node (lf 3391763) (lf 1044949472155336716) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 828752495148138532) (lf 10134610055)) (node (lf 105015105872015) (lf 1080976068271767568) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 1008906378532208694) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1098968479434702884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 3383707) (lf 8781713136357328388164) (lf 9346855575561)) (node (lf 65424767508503) (lf 1008918473160097820) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 131955086458956) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1130538759554515012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 94568939716652) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 8855220876281263800364) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 882790748243132424) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 8707745983091911983112) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11208532105) (lf 983107) (lf 11208532105) (lf 11208532105)) (node (lf 47834058006599) (lf 8265060175009817395246) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1044920335231418382) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 936849887092736014) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 7305739396888977145876) (lf 1597575)) (node (lf 15772000427) (lf 86869471903760) (lf 15772000427) (lf 15772000427)) (node (lf 1477237857281671176) (lf 7896026217641687826484) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911015) (lf 1130512368053829652) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3440987) (lf 936856485773213734) (lf 13624270987)) (node (lf 11216124826914795126800) (lf 918821190502694940) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12322920488879339946054) (lf 8855337980866691924032) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 101165472088112) (lf 1957999) (lf 1957999))) (node (node (lf 3556941843) (lf 138549404860432) (lf 9076897092324469669996) (lf 3556941843)) (node (lf 35737953558581) (lf 6715389548831227346974) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 1080980466855444564) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 134154378502260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095695) (lf 98966986227764) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 864785694508711980) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 698140415009931276) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 936831195260567564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 9003074038853966594068) (lf 4630683653)) (node (lf 130303739125925) (lf 1080959575597105168) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1130511268676403222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 3228009) (lf 1062957271447273520) (lf 112711552835717)) (node (lf 64325255864357) (lf 95665565057052) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 123158187999296) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 138005219033136) (lf 7584211053) (lf 7584211053))) (node (node (lf 5838725143) (lf 10939727900) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 8855256897381701435422) (lf 516157) (lf 516157)) (node (lf 778323) (lf 138554572243056) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 1108015261108060268) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773132750418740527108) (lf 13423370312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559225) (lf 116559775957036) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 138002669076492) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 936849886958518284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 9002902903167637831702) (lf 2617319431)) (node (lf 61026184060967) (lf 12214255632) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 138550545711156) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 828752501791981604) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3342709) (lf 1098992670636671032) (lf 43433863667727)) (node (lf 134702322458773) (lf 12214255644) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 1135017065582624840) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 1130512371275055172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551422750854) (lf 878297596391964716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 116558836432926) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1130481580922486792) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 7305586267904576503816) (lf 1007723) (lf 1007723))) (node (node (lf 10847144907794593103878) (lf 123153356161059) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 7379517380278345973806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 747682759824424974) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 8707908114877520871436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 936849888569131044) (lf 13355901063)) (node (lf 1071961176664260774) (lf 8053702672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 954863184614424630) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1130504672680280102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035244958226898321416) (lf 3342721) (lf 1071971073811923014) (lf 10035244958226898321416)) (node (lf 101717107957927) (lf 13690830876) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 1080980466318344270) (lf 47834326425623) (lf 47834326425623)) (node (lf 64329148440629) (lf 1044943975603830854) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269907) (lf 13087637548) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 114359612276744) (lf 14832804045) (lf 14832804045)) (node (lf 8389599297) (lf 1062963870396416008) (lf 8389599297) (lf 8389599297))) (node (node (lf 15637733513) (lf 16913031292) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821732469624815622) (lf 8265096203806836424750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1130534357884059662) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 936857583674245134) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 1098992667818098702) (lf 90119)) (node (lf 101166211170440) (lf 105557411463184) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035937878814244998) (lf 1008901982096457774) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 1130485979774369812) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205138888510980100) (lf 3391829) (lf 8707755005684329529380) (lf 9740205138888510980100)) (node (lf 26941189365777) (lf 14227767312) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 9298122883533751631926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 114360350629926) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 107213926793232) (lf 9076861042636729712710) (lf 1204243)) (node (lf 135802102669479) (lf 1135023662652096540) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419007622332438) (lf 131949449314382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 900827139535339566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 1130533257969762312) (lf 6510338127) (lf 6510338127)) (node (lf 8121098305) (lf 9076861008551869251592) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1597587) (lf 3244337) (lf 8707745989688981749780) (lf 1597587)) (node (lf 26941055131685) (lf 864785690750451728) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 864790089736650804) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1071941933398343700) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582155) (lf 3375457) (lf 1044949473900167206) (lf 24740152582155)) (node (lf 7717969971) (lf 819749693805658140) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 112163071557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143398363182) (lf 138001997414448) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980840616371454885892) (lf 107213926793244) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639543) (lf 783713204634501150) (lf 8120639543) (lf 8120639543)) (node (lf 15101255881) (lf 138552693194836) (lf 15101255881) (lf 15101255881)) (node (lf 2023543) (lf 1130533264412213352) (lf 2023543) (lf 2023543))) (node (node (lf 1835166) (lf 100066497855542) (lf 1835166) (lf 1835166)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1130494775330652172) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 936839992024809494) (lf 13221568645)) (node (lf 130304812884109) (lf 900818886352863248) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560226109437932765320) (lf 12080234548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 138002669158422) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3195245) (lf 129756331606064) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 918833285130780700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 12885884992) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 114361558589496) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615985488019) (lf 548892) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 7896107270340352737310) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 137998641618964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393785) (lf 1108016360619688046) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12148121765) (lf 639043) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1071941932861472780) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 9076626823570268815372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 1107999867609726998) (lf 2617434119)) (node (lf 91276186993368266130636814) (lf 12885426192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 7896107283534492270646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 114360216412196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3449251) (lf 1044949475913433156) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 105561169854492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 954875279242330188) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 1062957274601717828) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683465875464) (lf 918828892922937388) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 131951999451166) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 738675560167014408) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 7305658325498614562824) (lf 8389566573) (lf 8389566573))) (node (node (lf 15503581351) (lf 131949449314371) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 100067235512366) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130504671069667342) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 6789077437138304417806) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 9076473705580984451092) (lf 1138821)) (node (lf 127555698213000) (lf 8053293072) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259987013) (lf 131953073193006) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 85222083657748) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3359063) (lf 1098992669294493732) (lf 1138699)) (node (lf 62125695688721) (lf 16107044880) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854107422429315212) (lf 123157516910646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1062940781927301158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 107215269134352) (lf 1099008065410072684) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 15033171996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134423) (lf 983118) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576213) (lf 1130538759688732742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551816850382935736334) (lf 1135014320159031342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1130537656016338952) (lf 6375989279) (lf 6375989279)) (node (lf 1729450434685173824) (lf 666609713886167052) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1062963871201722388) (lf 1409359877)) (node (lf 33538393350157) (lf 94566053412880) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 864790092555223092) (lf 13490512009) (lf 13490512009)) (node (lf 13282160193960349040712) (lf 738675561106538518) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143965709) (lf 3514795) (lf 8707908129171172032550) (lf 42333143965709)) (node (lf 12282388627) (lf 963864884028997660) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 8855392024062220468288) (lf 123159329734856) (lf 123159329734856)) (node (lf 1080995317913796782) (lf 138004279394352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087049461892) (lf 109955995164700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120705081) (lf 810734802398773278) (lf 8120705081) (lf 8120705081)) (node (lf 14363033800) (lf 138552827412566) (lf 14363033800) (lf 14363033800)) (node (lf 113038991888536552793096246) (lf 1130537662458789992) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9298077842039919706156) (lf 12819292319) (lf 12819292319)) (node (lf 942115) (lf 828747552983023628) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 828739301008605196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 7305739397988488773654) (lf 11074183301)) (node (lf 1062952877763674252) (lf 1135006070465789968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167996939) (lf 116560312827956) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 1130534358420930582) (lf 16040960235) (lf 16040960235))) (node (node (lf 43431850270731) (lf 3244399) (lf 1108015258624950320) (lf 43431850270731)) (node (lf 134702591025331) (lf 12080021532) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 116561655005256) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992432) (lf 1130533261190987832) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118208171532423) (lf 783715955963707422) (lf 118208171532423) (lf 118208171532423)) (node (lf 352283) (lf 918821193455861790) (lf 352283) (lf 352283)) (node (lf 1810587) (lf 138001057775643) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 7305541231908302716936) (lf 8121131113) (lf 8121131113))) (node (node (lf 15369412773) (lf 116559172272212) (lf 15369412773) (lf 15369412773)) (node (lf 1728707) (lf 1135001672419835948) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1107970729880502284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 8560181039900245147660) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 9076861016248450646038) (lf 10134560903)) (node (lf 96218744414351) (lf 109959216431120) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623227781164) (lf 1062939682415673380) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 95668115988618) (lf 3441021) (lf 1107999870696734788) (lf 95668115988618)) (node (lf 65425170178103) (lf 13422362652) (lf 65425170178103) (lf 65425170178103)) (node (lf 16443416773) (lf 117661435084876) (lf 16443416773) (lf 16443416773)) (node (lf 16577880275) (lf 1098986071620747332) (lf 16577880275) (lf 16577880275))) (node (node (lf 153935386148872) (lf 954870334929666092) (lf 153935386148872) (lf 153935386148872)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 137997836484616) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703836) (lf 936849886690082824) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005875364007) (lf 16107724912) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 105564793733166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130512367651176462) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 936838891976294414) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 828743699055116308) (lf 1138823)) (node (lf 3020251147) (lf 819741997224149008) (lf 3020251147) (lf 3020251147)) (node (lf 1477237857281687620) (lf 7084369478396991160372) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638257831) (lf 882790749048438804) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3539287) (lf 828753594659766310) (lf 11476770955)) (node (lf 62126769446929) (lf 774706000279355420) (lf 62126769446929) (lf 62126769446929)) (node (lf 61029271330887) (lf 12214796342) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368015970476) (lf 1130537658029604902) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 131952334995472) (lf 9076861061328427384936) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 138546787581980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650887) (lf 117661971955796) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461493) (lf 138004548681836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546511) (lf 954862087988478004) (lf 10671546511) (lf 10671546511)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1130481581190922252) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8559955859918876213260) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 8707908119275567382548) (lf 2483134469)) (node (lf 90673421184014633310388236) (lf 900815587817930768) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 8265042163909842763828) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 137998776008726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 1098979471933243440) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1135001672419213340) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 963875881427320896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131407344877742) (lf 138004682096688) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3691175955) (lf 116553870237724) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 7527091324072197799966) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 138553498501216) (lf 761939) (lf 761939)) (node (lf 135805928259798) (lf 1130534364192292972) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1400995) (lf 109959216431139) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 8855392013067104190508) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 891797947766325260) (lf 1990885) (lf 1990885)) (node (lf 3358987) (lf 1098955282677366796) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8707745990788493377558) (lf 1105927)) (node (lf 26941189349415) (lf 918834384642424848) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 123157382692916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 747687708499165220) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863553039) (lf 3482023) (lf 1044949475108126776) (lf 43433863553039)) (node (lf 101716973625493) (lf 1008906378532012060) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 1080973869785677896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057856721) (lf 1107986673805738040) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870386419851410) (lf 10940039198) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 10603839518) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 138005084799003) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 7305577260705321746440) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 810743598491795502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 698140415144149006) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 1062963870664851468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 891802890870849572) (lf 11208351879)) (node (lf 131403384938639) (lf 112158239719440) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 12214452278) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1107975678689460260) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 3178881) (lf 9076861041537218084932) (lf 26939175854093)) (node (lf 65424633159703) (lf 1080976068271767580) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1135019264605880396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 114362497417243) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 1135001675037114412) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 783720901215895596) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130511267736879112) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 936857583271591944) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637733541) (lf 1597560) (lf 15637733541) (lf 15637733541)) (node (lf 56630687899719) (lf 112161863598126) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547813) (lf 1130531059349127182) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 8781478919489890746382) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 936849887495389204) (lf 1204363)) (node (lf 11745452171) (lf 10603446288) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 8264961099116549947444) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 114359612375060) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3473755) (lf 8707745999584586399782) (lf 13624500363)) (node (lf 11216124835161333678096) (lf 1080950779503951900) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12322848423038629232654) (lf 9298059838636526469184) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856700463) (lf 138001057775664) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3557007381) (lf 1335312) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 7527046288075924013086) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 9298239993616737894484) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 138005085552756) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14966579343) (lf 1135006073083625524) (lf 14966579343) (lf 14966579343)) (node (lf 4362592287) (lf 9298023798844391161900) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 1130485979237498892) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 8559964867118130970636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3309881) (lf 9076861015148939018260) (lf 4630814725)) (node (lf 130303739125901) (lf 95665565057040) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638077641) (lf 918833288083767348) (lf 15638077641) (lf 15638077641)) (node (lf 16175145189) (lf 891797948437413910) (lf 16175145189) (lf 16175145189))) (node (node (lf 94567463469188) (lf 3260777) (lf 114362497417264) (lf 94567463469188)) (node (lf 64325255864341) (lf 11677319196) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1080969471739166784) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 882806692436803640) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838921751) (lf 8053612572) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 819742001653530654) (lf 499763) (lf 499763)) (node (lf 778315) (lf 16912449656) (lf 778315) (lf 778315)) (node (lf 135805122822326) (lf 1108015258960576620) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10773348927599370608674) (lf 954875276826345539) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624304824) (lf 8855401020266358947884) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 1044920335097200652) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 8560117989505461846028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 9076689879462610255894) (lf 4764803079)) (node (lf 61026184060943) (lf 900825483422728208) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 8855301946572114755638) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478797) (lf 882795697320525860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81604190059559036492267526) (lf 3162487) (lf 1107999869891428408) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 918839882200645660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509764628) (lf 13422755912) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507124990160) (lf 114362363895876) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1543675913) (lf 810742501865848876) (lf 1543675913) (lf 1543675913)) (node (lf 1564851) (lf 8855401012569777553438) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 698139315229851656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 936831194992132104) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912192639614982) (lf 15033720928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1130494775464869902) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 9076842996352382992396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 8707691955289546227748) (lf 13356032135)) (node (lf 1071952929991475342) (lf 138546787237904) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 9298113876334496874550) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 882796796832153638) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1224988445433233416) (lf 4496523280) (lf 1098992671576195142) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 8053702684) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 116556286296142) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867093) (lf 1130531063107223622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 878307492130979886) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 138002669043720) (lf 16980353237) (lf 16980353237)) (node (lf 8389533793) (lf 1071971069651173384) (lf 8389533793) (lf 8389533793))) (node (node (lf 12416491657) (lf 86863432089616) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 954858786567913518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 1098963530759962638) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 9076689875064563744782) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423a953c13f07f94a9684784d520214a8e0b19042a543003400c84f305b604ba94fc8a5101d4a763a49090a537174c31852998c321d0494bc5c50d6d4a5628a850f0abd4a4e45288c0a52318c490e91f711714a3e12e81dca51b171438d528b832e055a944d07901f248947f7528780fe4622942c6e90bea173a941c5f509de480a459c3c911654a0602d803307b6021c22c80f901f63fbc9178fa8a4ff0124917527d85ee497a93dc847118618b293cc40d084218c42eb9080a4ef00c40168fa8a4eb182c28083fca4e722943d943178c3e01cc2044315862a0d7c18b527180c2024400551e9835e47a2937c71b055a1a6a92fc1b124bd49b60d882f303be482c319526b8362096c0ee80df24d3202c933c8e10f8d499628c8408a4c700440068152a4c300340aa525f8c06019c0ef525d8796100a174c079080d0b96174835705c9496e28b84028e5b10d42f5864482b7056c618838716f5056e1be837706f22e1a0abc15b0032055a315c5ff0baa1b9c31588b911d2237c3964725821a04a238fc7070e022c1234dc7250b6e1c7a34bc69b0b6a1a5a92cc4a70af2124240bc8d7102d495e38087031965206e429881aa4ab1804318521f900e217c0ee80d7243d494e2fc81d4a4a3193c357524f812a02fa926c3ad061d492e0868154a49316cc2da86aea48f035c34f9004a48b02c457a5243908e230a920c6010c0642820e0c1af006e08cc0e0523f821a04ba91ec6e32477193c34c5239812a03a291bc09501851cee39d85bf0e7d48d60da92338c4207c2234c3a908d120de4738836a463092c129821b018148be04a80c0a45b05fc060522b897e1bd2914c7091176489e47588d8a44b02540755223836e086c014520780be481a910c2f303bd487e307921d87860fea90dc08f01d948661e1806b07f9236e40088d111b5485e1ad836d04914856028812aa42706d430e85cea147017402f90a2950b1acc3d64a4f950a293c37f8a4a950b1c043818a848ffb021c3fe921191d61eba907c8e1104d483631781dd24171acc45c520991d2208a903c3c307f6021c42f88e90f59466e00c919aa40b086413d48ef91de22264738888a4070f2421d804707dd48062e787610dde157a8ffc3c30362201c42f81df0e520ff28fec4390c8947ee0d79167038947e61e083da9f2700dc01f8f92a3ef23a442f51f58a9e157424451f3835e07028f8c06f011947be13d86b0a3db184432251eb8ec21bac2af51e98576176401d81c2a3cf1c643b951e5821a04aa062c0c5001e03228f1c175074604ec0c951e182ea0e9406e8194a3bf1c5438785ce88d30864140446388c614e423451dd8a0a1e8c3f951db9a661de469a51d9997a34cc3c08d368eeb16043ba51d78ebe1dcc3ba86e90bde173a096c12d002204c28eac05107d51e76005879d0f35474e32a8456881701f420547dd91ce1f72205c3cb0a3e187c20551d18bd60fa28e7c6c30bfa18ca8e6c5d9038146761e5919ca397145c204426f813609bc07451c9832e471e0aa919b803e03aa004c0090002466a8e2c2b106e5470e2be848ca3830aa418851bd832e46f407451bf8a32102a8dec01f02a946ee1ca839703a946e647488b8956b29dc57c80b1156946de0868158a3470f2c8d151b5879206cc02980288b3f167c23a84ae919b23a446651b39bfa37ec2af51b1a35222ea8d7c5f900a60fb242dc8a510b546b60cb91ab82a6007c07451a991d61ff28d3c19701dd4696374873ca34714642138404a34310a48cfc615232d467628c842708114636086804f05ba04ba402c19723191e863d08804814305fc050519b8bae18c48b083dca3330f2c20251978796101a8cac62304f946261e59188a3270724014415d803e05728c8cbd10ef62f4a8c0c3a9077d1fbe8c087ee893f127c8c7c7a50fe94636075801f02a5462e32786aca313188c2035187836a07c28c2c38d077d460e0888152a30323d4453517f8796102a8bec3cb0c46102a8bdc1b50c4607c28bcc579094e12228bbc38f077d45d642c87c191c21f0243ec8f510f91f5e46887d69193238446451738dd21c6a418c57909111ea63d48830a2e3238447c516f8af645b61ca916b8ebe1dd28b4c8eb10ad223e47a888e91031f3c45447a58f4a220240ac8ed10291e8e3d18892a2cf216c4528802a2cb0e3c8a25163905a239c3f3516190ae23ac45d515f82f605fc075515d8c9e1a4a8adc82d11ce23ba8acc21904f9455e3098644a2ab086434681cb0495454e2d98738a2a316fc2e286aca29f16cc2da86aca29b449c478514b8c321ce246ac7a511a945260db81b906e5451e29c87d109461ea444151458432093a8a1c80711d221528a0c4550abd44fe1ac827ca27b1d7c1cb868f0eed1f9642587cf91da1f923d3c7a70f9d44ee0e38393049120ae476882aa2730f341e7855ea26f11b42af5135870e15d4892513389721412898c07d080d44be10c839306e529ae0b985750309286653580dd14311eae3d5888f0a0922ce2fa83ee8d6b1fec359c8e9100d03c635985bd0d6903be077801701e11e663cc88b30b61207e46b881e903b23d440e512d91ea1fba3fbc8af0fed44ae1c9824aa25316c445c88e91165449e3d387eaa24b05cc05681870202448e3f288ed0f9529de53b8bad015e28ba53bc0ad016629da890c453090d447e32d836d0abd) (ReplayFast.packedGroup 6 0x4b563c79084a473065c91c52cd82c605948219011021a012496b812aa39741cc041820701f63ea407c8fef012a183c02e81b10c2639ac73392c511fa42048e592a503ba4aee12a80eca54b03ec7d483c310122044475884710ae219c1ed83dd07fa116427c85db234a4a92940c4d5211d472e1e1805d05d60c2490d90431012201c47588e910ae1eb4940815f0092404247ec3c90bd610e402683ed07de120423884e10abe144c414c59b0a611e3e1e58613085a472a382d2a320f9176e02480f9245e3fba176c0490181036e84482ed01b5169e2f0908e85db4b0417645a58dda0dca176c5a70b46421402f82ed0c2e1844839908d258a021c3d988a5101e4b840ee42eda10a1c1402f85db258a021c17690730f1e41e2176d07900be4b1404381fb20fa06d43d988a51052176c2d281f104aa4b6417645a5a122017c2d292c5010e1ed4423886724ea410c0fd907d0b460ff427c92070bb6078c47e86430e96337a47ec1fb20fa4944846849b1fde0594808883f832e492a382c70521091e3e2d385a30f66229440781dd04aa0974846872b8da24942382c05f0bb617442d385a50b464b1404387b50f66211c452886711fa203c41f882907fa13e4382907303ba4aec374908f0bc2420439591fc8e0b4b7c0da85d120f24b8c84785e1210247f435c92d525b209543a881f10f1e0bac38283308bb7422c2ee90810792176c30a92cc8bb7421484585dd2102176c84785a50b46017c962843909de021c3da884710ce0ff427c852ea5cb211c47248b591d622d42d8522182be410a8ffc4f505b61c8206dd0892582036a634c1b100ba228630692208d43193c34a4229878200cc1ee40db81b6422411486a120e51cae36892e121191a8684292c50c1e06c402f83c3010e481c3d787b50f6623ac42388a5116a219c40783fd2436077412a88a121221cac2d886470d42423446cc6d10c221ac2450c60f0362077412a83c325d90c7627c82ef85d60562176c3b7053e1b148c5908c845f1b448c54229a1124b7c8448617036a036c8ff908500be0f0c2f3865d1cd2399496280870f5e1ed43d988eb108e229442b88d910ce20a463482eb03e2095483c92d923fa42041ee83db08b215ac18e90910c160bb4177920707fa112c2c584fb0a8e228444c88af11ea210c438846504520edc14c4229845e08a41a9431d84aa0bac969908f0e72171437286950d2208943b28299063a1c2a96cc6b9259131a6842805f258a021c3da884710ce1ebc475885723fe0f0c96c92c50c2e4b94634843921020f74969908f09aa40440b192e720854b4e3748738a57f0f2495f51ffa10a4b4c83e81fb20e64b1430781b100be4ba40ee82550786021c90387af0f6a1eb4475884711d222d443391ff21224bb630992bb0b8a1b942d886a1211a4bae36886b0a5d3017c96ec80711d21eb49628086a5a7017c96280870f6a1ecc3d68847114a23a4433880f25ba41cc30791ff2122184c96992baa5bb4b74972816302ca410c80892e78a3646da972c30d25454b8e37481630e7a0c3482140dba1124b0406d52e184ba41e296fc1fb20f94b6e3e787f0a59f08841b952cd8846101a908d21110ad4b0e0d8860d05ee077a960c615079610b4203473f8dca1b9c84785e90e41036e8459089210a0f0c02f92c5010e1ed43d98847114a219c407873f05d6486c83980db20fa0c1c182909124ea410a06dd08901b64a8a95fc0512581036e02f92c5010e1ecc452880f0e7e0bac90d907301b620a496692dca43706c430781de8e7f036c02f92c5010e1ecc4528829101e1ed442388670f5e23ac3cd83c30e7e410c96790730362183c0ef83fd03ba41e40a1825504b6002c90d8fee8e7f4b6c83e92c30e7e4afa961c7b3114a20a440792cd0a3641cc0ab81b10c1e077483c825b25851ee63dc8092a5b74b6c96ec74b21214b6e309851b0e7a4b4e3748751211d036e02f92c5010e1ed442388670786036c83992d325b34244305927507fa410c27c81fb20fa017c96280870f5e23ac42b83c302ca4044925907925ae14b40d183b714c94b5e26584f107ba420296ac3b720f14b4e02f92c5010e1ecc452882901b641cc9669043259e0c1c0b1907ca5a323b44548598a59f185c0da81f103f6095483c92cb20f94b3630b81b503f60c3483e81f104aa41e4965c6cb25930edc14f40db80be4b1404380db0e7d4b160158033005e4b1239fd0910c1e06c41e187af0f6a1ecc4758847114a22d4433880f07fa077c0ee872b04aa16c43238649211a184435b40db8c1e06c402f80db20864b1c3d9873f114a0bac40781dea58f021c0af802b00664b16808908109e20f242f592c188720fba39fc6130c1e0f0c3da884710ce0ff427c873e81b7183c0d8805f0786146c960830902ae0564083810d202200bc04392070f5e1ecc47588a50f36203c00581dd01b64b0e0cb8feea583183c0d8805f20fa4b0417581df100e23a43d6808702ca00ac0199011210213c48f252c1a0fa146c0b28159021a404295fc1fb20e54af612d81dca5770f0c0d8860f03be0ff417584f90e794ae612a80f2a56f219494f81dca56b01248f25241a0e606c4920907904b61b2493d81dca43f06c490f527ba4f62042959c00d003a17d427783eea563003400c92af89e204aa956c74f211d4aae184851b0e754aa630c874f234a)) (q (ReplayFast.packedGroup 6 0x421406d841121020c0c00e800d211217ac20683ef09c20fb42be88412022015c7358e670c8a1ae438281fb20f241cc307815f208601d47f7825b01f24a9440388e910460a74414847108de4bf47d448c791d6231a382c303257a01ec3824303a10a0c0c47e48cf91d21f1239fc8e1119d0c0e8448205060513a611885dd08ba4bba181cf652112036c208908110824044181861720e641e40af90430bf6017c0d88611211a09740ee880b11c21f1c2f5840d235601347d480fb09d2062c0cb8fef0122037a274c0db081a41e47b28411210242242f583030c2e41cc308908d10824044309909102be410c8d580110bf6017c0d8825d03ba204442388e50b7a16fc7358e6724c6055417584f90a1e13a419a873f0e424bb439744e9801e0f2427483e708ae20a28d5c3c91cd6399c1f683ef0afa1384414847108de3ea484580fb0d7e46aa181cf6520f2487c97890791eca487c84480db081a104484085eb03f641cc30786450d720f2402f91ab009a3ea41818fef04b6024414f926b257f0ed4398c18b03490c0e0098011001e41cc30786b920f2065c93192f502aa0bac181909109f2486c4088807108e23a4472882301e6095414e823121161b4413e82210b9e1b9439851ab8c1e0f2402f8e6b1cce0fb41f7857d09c220a4238846f1f52422c11891ab1fde096c9529221a4120a728d5c1972356201c4748823013a03cc12a829c90534a54414855ea357183c0d8921b03ba0bac12a91aaa43f422406d8411210221049109010853f06c414f48fd91fa4212420c5eb108123f647e90730c1e01ac0d8907d0786036c206908920f24af47b292bf261216e42dd85eb0bce420484593071fde096c98281dd1012201c40588eb11d2238442b88230f8e4b6496e921f202204340218029011e038424d930da29e423290fc5eb2102174490f803d07bd4b7622e92dc91bb2044386884711b94c2e0cb8154a61323f495e8f6520e641f483c860f00d606c406d840d21124c1c7f7825b03ba201c40588e911c2208c3e3930525b21914308908d0936038404892dca60f23f495e8f65257e036c206808d001e4b7a982c0f725bb0b4c7d452c7a1024b16023808ca57f410c83e88fd257a3d9406d840d26094af6041820691fb036c84488fd0bd6420420881fd1ec923f6844907d01b607f47b2841121020594808884189e24afa305c8f510820d4a06dd08901b6182c03c8fef00e63d9403e904300fe41cc02b801d20f210b430a80f9258e1ecc452880f254a183492d90908c17036c84488fd040a182a958c767175d291e2d392032101182e84480db210a291c839860f1eca182c83c80751fde015c07c92dd254b06c495e460b9eca410c962815f2022291c040908520e6183c0d888fd00ae003400c92cd20f242443099307010e03ec7d4860b256204a40959081066a0ce495281ad243607742918529027e0a2c64d53078c1e0f0c3da87b3108e2294433880f07fa04fc90d52818dd21cda90fc5eb0bd24a048404a4783f623f6842930700e241cc307806d1fde01bc821907d0786015c0068019002e39ac733844502c2404452392cd243e41e484888e901ee21547d488fd210204ac06084cb0b4e11641eb4a4780e241cc83e806f20860bc40368fef20f22954537825b065a28dc52382a924994c1e8428f6520fa015c006870500f601d48398fef0c1e4b141e1816520224c1c07a921f1f5223a495a885525ad4c1e96283c3010e1ebc475885725ae4792981c5e70c9e1b4434a52d78b4e4b5a8e3c6070936487252fc2f12435036e84480db1eca4c0c52f80db1eca4224102908520fa4c1c82181fd20e641e48e3929f888a02328e3c60f00d606c4007801100823ea407b8fef032e03a40a991c704aa0bac94f8864a60f1114982c08d008605848085303879618542188406a5cb1cbc9728810a603010c04652ff871e092252fc0db1eca42241028a5ea5fb08c484552fb87920fba52fc44520fa29bc0468327065e0cb40218a5f14a9218e070926710c54a7e94f81e094bf291c52f82a9071a0b7a14fc1dd053e48269048806a5f30d6413d42d38082023206dd08901b64b04169415d82ba03a297bc2f103bd4b561e4804d25a90b4e84282d320f14bce24d86a28b4f13c427985a72101182e2e88e6b1cce4bca240c33903490b4e07d8fa901f23fbc24085d11cd6399c169907d03f641cc305909125e723f484085e1211e1ba4979901102be410c0cb92f58a360c240ab52f385b613cc39042d382c605948219011032e012408691e502aa148c0d342cd85a60b341b948a183622282978c0fb1f5203e49738feea5df192433652ed8e86423a932c61507964992974c59d09da14ca932c42d24c94b7e0cb80ea890312049609084a39717042e18028890312048e59072a38f0f0c1fe84f9238d4b361e182f724ea486c944d29f10c9472e8e5909120f2182e0d8860b00be03e407d8fef1f524ba443288a5101e486c0ee82eb05ee09548d690428903472c84881b500be39ac733907901f203ec7f78fa9012a4ba443088eb10ae4b340158033005e420480883c90bb600a42408471021e157c0cf9288a59b0f0c96692dea5d30f0c93a904325cf065c91251cba39641e2971c3cb0bce013421192d589060fb28e5d2d523964b7c07c8fef02c6410c186851b25154b8624084710abd) (q (ReplayFast.packedGroup 6 0x1da42248547113223d43f181850e3e13c496b8529257a4202064ca470262010c29684cb09e24b5c840803907ae3ea422c80c9035a48bc11283b51fde0a8406b829a8c57036c84286010786291c92a88b911d2217c1fe84f9117e234441e8131008601c493a9043021a056417586cd076e0cc415b812f09e618ac84752bd85a600e47d452b78c9e1ada954c10d25510f76098907303f241f41ee90788f27065c07443dda55a036c842925507ba22f42cb88e111f20edc3668792a55b04c406d85d50bae423c941908087bb036c8428601078604c492a88bb117223ac474885710be0ff427c852d0a62132c21d9081007a0f72932c40f24ca4202955c84710210c760d883c3100e217c0ef831d07f94aa61868158a547010c8f8529380864a3e038808ca4f31154246526b85fa0dca523c13101b617442eb8a46a4cb4a0c956525b80da0232921c00f01d947fe06d8601118647fa906c1b104ba1b0c906523387fa208e43288a509a72304267c6cd0c5d0f6e01e83c3117622e447588e910ae217c1ed83dd07fa0fec26984cf0b16112c2a388230a09487e9058630a39301bc8e451ff83e218ba8dfc61f24b529be537908c910f23b444347e58fca0ee28d5d1eb0abe044c2644131826241e28c1c3c107b945f6360862ea26306c40ef50898362180c97b4f658362471c13292b694df4aa406d4a6d81ea021a52ac07b036a0c3491948fd83624a3a449d2870629208e44988e711391f1630192a48f671d5406d473d8bae17f4361862e8bb703ec0434515a5a2221a203c5d504eb1d3c92a426f8dd217d48ff41f18d9a036a098c0db0c4e082c098904300f607c41e58623237d07c606d8627042204c4821820b1eca42141e186010826017c13a844703e213e429283fd10be23a43d6826f202209c602891e483e3017c06d8413060a01ec0da8e6b1cce05640ab801f00220434088818b202209bc3da87ad0332065c42388e91fde219c3e280f9238e423430e81f104aa09c406f837301220ef47d4833b225e02fa13ac05f01b6104c30083c3060a01ec0da85db09f20ff442f88e90f5a09bc808810d0a2a017c7358e6725d24a5489c8407005649dc04c802884df017c06d8413060a01ec7358e67005e021c07c8fef032e46b48c1826f04ea0dcc1de81a48bb7055c0cb8fef01f229b45378a550e52144e95590908263036c313820b1eca016c0af9011026201fc3119197081a108484083030a2e42442ff88230066036c2eb83c11176230447588a510ae1ecc1ed808708b203ec2ed8fa8860701fc8be41319eca057c808805b0266036c3138211041642142098303088e13c402885130a4e014427881310b4f0ce40d6451381b618041e1852d0b3a166c3668513212249d43a48865252618ca289c3c901b6189c7358e670c420c1c39e91a50b6e1bbc84783f10abe1d3c237908b0dc61dbc238c7671a710c0e06d9085082618041e192e90b4e13e41fe8865114a23042388513005600cc93b9081079213c48ea83ef09061744181908a8a27036c84286010786104c27c83fd10be23a43d6886111d6215c0da8e6b1cce4b5c043853301f203ec2c88fef1f5244e42908077012a0124262802888e3169c9748e6b1cce144c28691390abe101c0199277210213c423891d4880f036c30083c30826169c27c83fd10be23a43d68865114a230404380fb1f52176c23984068b4f036c20983c30a5e132c27885a709e64204847874f00660f748b0925490471d2493c47058f6a490c3174647a4861ed2203d08b0807174c181c6c90c5d036e84483030c2a0f2c06d840d0806101c7b24403a1120c0c30a83cb01b6103438284030c8e0bdc411909091cb20442d88847116d20ee03e926489cb13942af4829879620ea382d1312085100e32381b100ba208c848860d03be204442388e501b6103484483030c2a20a41e5870500fa410c0af90112542423c373874308061cba469c3cb00fa147c204440389f2100a411d089060618541e5882301b5191e84483030c2a0f2c06d840d0c8e41ca414c3032112185406d840d079620a4203c073080d20ee2068406905341f47b283030e0a01f49514823881a496a382c30301b610348cf90888c8f01fc2034303a1121c147b28205210a0c0c3828f6500e241cc307806d1fde01bc82180570786422483e8a5f1022211c43386470c22184c8469091093614041ff46478c8e41e23e3c3b50349191e18187051eca01c4839806f208641f417890850c1e01b47f780570786422412d8a5f1022211c43388e50c8e424418a850107fe126c84687c70c7e453a3e3c01b003a036c20690890c8a1d2c3978be30dca1aa42e746478606015c84287051eca01bc821807120e6297c408884711a601b47f7825b0c1e422432385e70c7e422c986849b0c921afc351464786061c147b28057210a01bc821807120e6297c40388e91076208c408884711a601b47f7825b05e2183c00d800d0032007400b80db081a422432286470dd2423c3a883b70662058415b81292021191e35c85cf0c8e4bcc84686d121160edc965829b01ee089405f8fa88e0b0c0c02b800d003a421406d840d211239ac7338411210217ac42083ed07de40442be84e10e0a17ec30b861120e642340d8907904ba057c0ee9043101601d44708fef0f8e03e424d80e101223ea423888288e0b) (ReplayFast.packedGroup 6 0x1392906c2b702594756310830d234908fe11f865323a947fe1d383be90c70194537825f10c547f615482dea3cf08842e751e18c02175c94851d5812e088a8e9c38d0e4939ae30c8e6aa2eb17740488039046202dc8ba91f8a3a3165c0d351cd8af61dba8e3c06f249546f630d917e85ff0bfc0ac51bb80ce42228dcc579090d46be32788a2a35b17543a98630a3571d543194c67874e0efc1ab830e968f17848c14b35966a2d1c09d8c66966b04fc09e8b34a34704fc1fe519d89e24bea8c5c5d711cd45ee1aa8318a27b17ac1f651258e9e18b2732c25b1cc9447e3099280a12315542444635917218ce31a85a30c6500d6084803501221e72847c4f511654236039919891d71d34475508b80e623d2842c2b3022d420622a80a09cc73984731855ea0fb0d9c18c50798f3e203a3e2c0630f8941ce30181dca087175c31750118c3610227f7d289148d3ea62f386449f2717543a986349ecb17c41f64e6ba2a21cda734d14f23d9399e308918a9ccb038493481dc94bf0bac0ab48fb8c46102247ac615081123b689c91aa91d7180c93648e9870a44923b4c0490ed1239e301920c91c7181c7b248d780ea46b2468c0752379201603a8804918b1d8c88f42538792094a45bc07b255122be02c87c489d31afc27448a580ba4a92451c3c92509227e03592cc913b0f0c93a489b80d6297a44cc1af239921e63af91e690a717ac8fe418582e606120c7c175031d06560ba81948ed71d643b541bf835e06fa0e2c1af038906f60d781bc838706bc0e1418782e6061a0c4c173031106060b98180830705cc0c143d787820f5a1ecc3c107b10f7e1e083de832705d40c9419182ea06420f0c1b103c107660d881d887fb0f0c1fe41dd836207720edc1b103b50ffe1e183fe8ff3214c3fc47ed90a61fb23f0c8530fc11f4642987d08f2f22bc3cb4847915e21e23efc8af0fbd1ed642387b48f3f22943cf4865914a21923e1c8a50f8521de46b887690d7235c43547cd91ae1f32416c8e710591eee47687ba8f6f23b43db47b991da1ee2439c8ed10e51f4e47a87d2821723d4085409391ea024a419c8f510650e2e468838a90df234447d484591a2238a3dfc8eb0f7d11464748450801723a4005464d918a19322d8c8b70b61151e4518546908722742a347d5913e151a3e9c8990a8d1eee44d854688a321bc228438b908a0e2a1a9c84306a5042e3e9810a8f6f1f5408540938f6e024a3cbc7bb0125002e3cb800a8f3f1e7c0054a6f80ca471a523c06b24350ba61e582e891f306cc92948e18ec248aa0e0c5df0381237e01d8f9291a70f348e947758ebe1dd2461c58f23c1217e1e491d490af01f48d1483d836646ea413c3c923a1204603e919c822f05f408b46f58ec21bd2111c1b70445115e1e6845683ab06cc0ea43eb87920faa1f8c3c907e1196e3b1865a8ee71d7c3b947718ebe1dc23b7c75f0edd10261e58408856b06e415a44c9879e13220d0c17b03411dde3af877687db0f241f643e987920fa2403c61f11a51fae03f917a8f670f248d744058b0244f2129c47907d9036e1b38361062103261299085019201ac83980651fde04c406d806f080a20143cdc15103c603ba202c13104a6421406480651fde472406d43ef8d721ab2129c131085e0f2c09880db00de146420241df8c0606c490f81de81b704c482180db00e21e6c83e816120224c048218131081a10bc1f7806921090936126835904a51e6e09881f901b7410c839813100ce032406d8603062e424417b907924be204442388c30e9204c495680db0c5a1b0c289908c8b5f22ec45c88eb11d21e6c46f800b0b5e1cba3cac073232d1da6094862b803e02fa1f7c1310192036c9568317212217fc289908d07de41cc90690788a2710bc27ec0730893186c8cb43ef885e01cc8c44317885e07c61e58517062d032609880db210a03240f883ef081e4204941908f0ea61d14289907c87df41e406480db07de4a721fdc64f0d210fbe95683ef20fa07c406480db210a180409881f90a360c24839920d14dd07c606480db210a04c49329079208607c480892ad02c241f409883fb03f241ca0f8d0790262032484280db24ca410c0f89073148e0fee84280db0c020f0c8ff88471022486c09f923283e30fbc0f8907c87df1ecc064431d8c020c748dc9254819341e41f780c920210f762f892d481930f74206813101b642142079081008e47c482181090192036c098908507ba103c8408047081a4ab40eb81b10c020f0c046806d1fde096c92081dd211620242f892d511d63ea43cd803524e10fbe06480db20f204c484283dd081e420402383c9081a4ab40d886010c4e13c41f785b30b6a17c484586c90c5a22e4474880703ba095412e908d0dc61ac21eed07902620f7482192ad019206c406d90850c020f0c92a88b911d2201c42f81dd07fa096c27c91c91fdd0f7695680c901b64214198c1b10c020f0c92a88b911d2201c42f92a703bd032606d9085026241cc03880c9081a103c96342a18fd60d4c4578842819341cc1ee80c903e307e409840c9a0fa41e48088a47026201c406d90850c020f0c7358e671cd2399492a88bb117222f445f88eb11d22384468885710be209c47c883d07fa0fec27c858b0c56424431081f12552410c27e813f0192165c2cd859d076e1e5419883830e6e1ba4377908f0abe)))) (q (q (ReplayFast.packedGroup 6 0xadc1128769207e4b5495653078bd610d412952d99cca023c7c392d9220e4c1c20890f72222210481f808f1f0e057c837930f832e4c362d081a6a60f446c96c91070c0e023c7c3805f219e4c1c87b85eb261a42c412e81dd2222203c21a927304a6021c0168fe0a61b4c1c87b92d9220e023c7c3805f03ee44442f5843504a63f84867808f1f0e425401880870f5e46a411592a9037a178c0fd911d21c20aec81f930980a2423a129c04d04a54c1e88d92d9220e181c0478f8700be433c79d8f3f0066481c0438493092e1ebc3d6916923521acc8fb88fd07fa42c40fb90950bca4aa497bd18323f215ac25c92f188ca21dc3ea52d9a5e2399247ec60911f93996867911b011e3e1c80592d921c2399435992ed03f642c2938c4f922fd399696c90e1260e023c7c390cf01f2016488d87ad0f7a1fec04392711fc2024497b903f24ea441c303849b03f6399485852f7a4e23f84206930921ee44442d0853309e644742f092a925ed4c2698385eb00a208041f6909508b208ac05b5271a60e48cc8839275207e080484a92712466441c93a903f0bca070c8f982b7044a1da2983c08f1f0e00c497bc20121294b660478f8725b200cc01790f7108240fa96cd2d91fc2023c7c390cf01f2446c12f8059260a1eb48fb88cd260e441c97b86c50d494c1e9198a6ea5db182445246a7857a4bb2352c6a50b521a9a97bd2f70852444296cc08f1f0e433c07c911b04be01640168091260a1eb446780e109364bdc96c9110a60b023c7c3808702c60594837903f10762104883841121ed4bde0478f8725ee446a97ec16320dd4bde24d8163220e41bc979c07d233d4bc69429110a5df17948fc52858c2a4a12963c609005a03d496352ed8bc6070a974c4530cb54b761548312a5b310a48835233811e3e1c9198411009a43da96bc5a109691e4e03a8792a5a3065c83752cd832e01d491252c784ca4a760438a8503b9077e0ef906ea50b10a41745275811e3e1c0af883b20dd49960478f8702c6057c87082d7207d494e8d09110a467023c7c3840d08224a72267c5970359077e0af903e811f023c0ef910700e610bc16941df83be438426786012465133e0ef90e1099e48ce1029116899f023c02081df21c2433c919801700e201b4858900b0f8a20248d49111088207fc84a84cf081e43dc23c83eb018613c4112903f00762262267d0cf258e48cc03890b100da402c3e286b31172133a919c08f00824994046408f83be43848678fe1246641bc0ff820503f2425488b90b1045600dc301806711321fec35992a5201601b4929840d085e023c883525383be43840fc90b1219e48cc8378067040a445c30181ff212a3f8401b822b11321fec35992a5201601b40ee82552487490c04652339fc2077c87090cf03fe08140fc9095222e42c42ec860325521fec35987c520164444220923307ff215c88341dfa222077c2229253219e49d485885a125a24b5c35c83b707fe402c03691a1220e01ac0ee880b241e0a6c9488fe104564b321ffd0cf03be4b5c1db86b9250a446c93a90b10b424b44222925300c64a9414f880f01ee21947f082d30a6201cc27c910709360ffa96bc5a103be111425a52858b42077c2229284a5a31114867825d22364a1636a84b4a4eb07f40ef526da3f2458431741df83be1d5488b431d80c60c72929d253222e17f4300911b0a26441a929d25303fa42c2929c44524e9077e93690b103be445c222925324eb183c93a5253a50a494a954c037045647ca942d2a9212a178c2f29284a553077c1019116a4a7077c88b926d2162494c8379089101246a495492cd84064252954c1df222e4aa487b92831082447481f82bf25994aa601f92d5038640fc15b82bd223a13cc096525383be445c867926d216220ec883806b2552402c952880923524b4487b8203212a4b5401f903f0386010c0869252a5ab00f415d81c2a5a3077c88b92831082447481f8203057e4254966c03b03854aa60ef91171076441c222926d216248ce035806f219e0234007802b008a010484a8fe1045647cc91987faa113019c178913083bf433c93690b10c06077c8838073085e4aa4963862d11721acc844806720de4b2e28c908ca58f175c2ea9285a1ee4a0c88e50898c06077412e928483bf49b48588603219e01ac0ef90f7250610ec88e85d521124a4e35988b90d9a18b218ec09101ee39920efd26d216201ac3018f3b1e7e175c207925503be0bc483783db00de0c74086903ea4db4994936528f9112210a936c1f5212a49b415d9293207d49b60fe9117251e011c02290f7212a175c03892c724da462488352c7807e103c0e191b124a949b6206842f0876441c87b9255007e49b445d52c5a35222ec31752bd80d6183c47e52bb8bae43da956c1fb21c14aa63619284a54f11e4888529da22243dc2f58252a52301b41695289808a02328b3c5e523e6459c8c14135826a002a844d2c5211201bc83752858892446a93ad10700e6467a938c84121ed49b68d481c2a4d31164258526588824442929c2b7057a4474279812e906b110404644918d82446a245c83505f50bbe245854b0921050e3599241148e007c177408f8c1e01ac0d883c30d6647dc9208a4707fa023c0a1800aa483183c03592338d664aec0ee522b84ee487e30e9186a4370ebc18944ed898e1bc408b44e589da) (ReplayFast.packedGroup 6 0x1e422444d389aa2d1a131cf3b011e3e1c8058059102643dc0198263010e1eb435984d32162423c79f8f3b011e3e1c8058059102643dc0198263010e1ebc8d4916924ea134c85885a30c06460c88b84cb0402483484a4f3f89a642c479f911b0c1e180c883911700fa494a88dcf3b011e3e1c8058059102643dc0198263010e1eb435984d32162423e95290ce9e7f446c870426384c6402a79dc08f1f0e204c87b8415222e444405386d5081a4b5a42fc09103b2037c0a0879c902749d426990b1011e3e1c80580591e763cfc8478fe1108213c488b9305212a00c41308263010e1034953885e84c7023c9888f8684c31764018860300b21ebc3d691a90d6622640e188af20e644c4152837f04c2098c305881304714c1693a84f1211e3f8495392e689eb447416e84f50259423e982911724ea014498d908f223a175426990b10c06023c7c3900b09e24bec2fc9095263a202445290cea63b023c7c3802d2352483690681c2a60b210493a52ad857606f293ad03f24ea445c95690cea2c317e48b052fd8a3245fa956c4d32162023c7c3802f2016016405380f90f8a203c939808702be104c8379111220e186c4085275811e3e1c01784d32162402c02c80a70c2249d4883860f219e03e4952880f24e6021c208911121ee467636a872c89a7134c88b92ad011e3e1c97e808f1f0e433c8ce90950062134c88b900b00b203e498287af23521a9c88e8165207e210427990f7256a17949548fe0a33b134c0fb9116a2fb0dcc376c6ed0569134e053861d09a6441c03f931722211086210919c89a7023c7c3932321ee134c018802d212a3f84953931c89a7444421984d30ba217642ea909522fa4472269c08f1f0e104c300900b00b2433c07c808724e6134a991c601011e3e1c20990cf201603e402c80332643021c93988c1263f1b34821531d8f664c6e2199110a627176495452e78bf2014c1f848d38132234a95dc601082600c4936c5d908d546ae32b8222a23741bc04781631f0d0ffe35c91aa87b3043c26441df8b8a16d439040a783be3f841ff911b07b2445c0539095219e29b62ec85fd0d864b1495443db805a016453640a7a2360f6488b86c1014e49cc460926d2221029e053906f011e3e1c1ed805d00be42c488392bb22214b6628c842111f54aee311881087b70ffc0478f8703be3f8401683da814f0ffc0478f8703be3f84016805b014e0f6e04380fb219d029e88892731182029c84a926d0d720f6a936c3ff22360f6488b85fd0c5e410c2e885d521ee4474219917d89de458602992fa87b71ebc8b485a107b2445c25a83db08664aea1edc3ff011e3e1c0ef8fe1005a4582053c08f1f0e0ffc0ef8fe122360f6488b85fd0bb244441ed9107014e45f28b0c4b3096a116421991f921ed029e1e181af00b600b445d88b9118246a48fb927311320ff40438139014e1e72235c705010d0f6e1ec91170bb20ffc0478f8703be3f84016911b0bfa109c23583db21ee168425a84af0d7211649364475a2c247e2235c3d9222e17640478f8700b60ffc0ef8fe1005a446c2fe9313010d0ffe1ff846b20dd0ffe1ec9117011e3e1c888841307fd11ae20683d9222e023c7c391110826441c20a90f71e823cf40af903f09e2168442f852b08d611d4288459f801e115a288c5110a16157a1edc08f1f0e3d0479e80f5201601e42d091990b3e12bc288850b08d6157a0efc3d9222e023c7c383db081a104c20a9111220e43dc026847924660fac2d984f11022077a1edc3d9222e4b6484a85d9223617f497383db262749cc460917ca5cf023c7c3805700b6016483792e720150f6e1ec911725b242542ec931307b6441c88d808f1f0e021c86780f911ce402c88890b100f2188c98bc427232d4b66989808f1f0e4c5c805805925b24c4404352d987b6441c88d83d9222e17f493988c1219e1b0c821862f21ee174496c5317a62e40fc1ed910700f24894968c08f1f0e057c968531787b6441c98b900b00960f2c0d98079012a00a40878f411e7a44449129319812a03040cf913788f644da98bc04b2626433c0478f8700b2446c1ec91170bfa1b0c12f80f9010e1ec4939920f11820a74821862f044a43dc2ea88f905ba447298ac26520e54c4e1ed9107011e3e1c0188033212a43dc2fc92d9a22248ce20f825289230b5c09443db811e3e1c02f911b07b2445c2fe8f3b1e7e48cc026804921ee40fc2eb84910c5e057c1ed449187b2124488b5233811e3e1c88d83d9222e17f4919900b09364b64903931181f2433a96cd2d922214c1e2eb92f6a5b3023c7c380310066425487b92d58bf210cc1295233812a023c7c39233006643dc95380c0a46748cc87b91110866168423c84aea467446c1ec91170bfa175c9199169117645f2919c09507b2445c2eb91f908b203021ecd111087e0f62732c07525bd0f660478f87219e4b6488880fb1fc24c1c87b80331cca4a14883923307b2012c84a85e525aa47e422c9312a5ab012c84a800d012a215442e92410f424b5485843d9811e3e1c86792d9222203ec7f0930721ee00cc7329285220e48cc88d860700be4c44858825d03ba2024407916910ca0ff427c931308b20f6426585a10a554c4e2d084aea623023c7c3930721ee00cc9429107246607dc84a85e525aa200c42d91f908b248ba96ac5e5011e3e1c01981c323e6)) (q (ReplayFast.packedGroup 6 0x19b61b6817d06c605fc0bd827b26de19bc014896b129619b44b3466f82f625b44b4894d0cdb03746f4845d1b2916a61ad836d049e241c2ae817d0a9e05fc1e491b5005224942d49379091a259c48180af1b7516a61ad836d049e05fc0be83c9005216ec4ae89070aba0d8c2a783ed091a19bc2d48da522be4d6c3368d948cdf05fc0be91b51cae457c0bf817d079200a48da836326b6376c336c25b26dd16a60bf817d079200a42dd83ed08b205ec4a5896b0b92170c1b185df03821ffc8d488c911764ae48af935b0d624dbc35c84ab01ba19bc33689711bea16a43bd862ca57317242e1836d06c61b546a9c6b112e7457c13d495d86b60db412789070aba05f42a7817f1b863a3c4ae8029036616ec2e185c91cde08ac95c8ee726423c046a983ed091a25cc40491a926263c9436a86ac9aa706cc6e1835b06da093c2ae854f1aa6259c2469379886a10dc1054d539aa62492990d197084a108c10552b986b60db412781b31cde370c11589250aba153c1e8848f12ce354e057890292e705fc0bd860f00d625ca4aec35b06da093c4838e8f1b861a740bf817b07920f2c7738f010072183c035895d1cde08ac2f291f31aa61fea4aece8f07963c04035860f07923b9c01c817f02f6257479282031b0a03ec20880870f5a354e3598973a54a25ca4aece8f07963c04035860f07923b9c01c8d5306da05c41b1840f0bae4ae442d8865230647e490e83fd0ad6116c25c858b0f7621fc25180cb04b609ec49480b312b94ae6035860f02fe05ec40787c512e7077495c8df8920f15740be854f02fe06d401483c90796123c4838dc31dce3c0401c89731cde07d40fb8d851e4a03ec20a805f0c024c824b9c22b26ed241e2a7855d0792123c1e59373045a177c4b489071b6636dc01f89731b7e1b24300840f258b4b1444c49738a9e15741e4848f045a25a448389731b75241e1168927015e241a4b9c6d50d9625ca483c22d120d4dce1e583c926e608c49bbc969124e4dd60578906a6e705f46d98db71b4217740f981f503ee36bc6ac8dbf0066105436486010c5e22ec8b49183099605940958d98a6e3371c6e185d306b60db41278da902fa0d8c0bf8da504fa09749b7822d1b4206cc8da80291b660f2c6db806b081e239a9b7c17d02fe25744ad8028a6db08b46d0536b808a013c6ac8d9902ca07cc6d75369827a064243cc57f072a21e29b3c0b3030d4d963559196a6c719cc33f85cea6c315940598187207e4d3a9afc1e70c494d763b186550abd4d6e0db81b504f54d662b490e0a6af05240a78028a6ab148425e8532a6a707a4105428385ba0a0a9a8c3c9079a121a9a7c56526494d3633e86710b9d1c5e38887170b9d4d2e2df85b30e414d26341848ea68f15a49a2423b8fa222c211bc23b068208da9a2c385015a061a9a1d0e71ef6104487c46a18da61a829a0c22d059123be2b687070ed623bc99e533f8ca2115a99ec4b909b54cee1bc828526750a0e2fb81d484ff0a0c1b0827ea677085411c53398cba45aa99bc4b90fa54cd60f18314a667078c998c0db04f94cbe2bd916aa65b1dec670532b898a045a8adc39122d5208640388fb06211fde13587f710410b168ad82c4831320648938188a65308541448238a64f0d1c163532588961192991c53d09b54c7634086750b9d4c6e0e382ab05bd4a861cb92a0a633071c16f531185520b8a982c5f125f54b462aa848ca54f15ec3b94837906e1fca950c57b223949d644687a9059149963f6888ca4a7071c170520d8896128a88ec68522d5446e8c784a2a22f186439b5111a2d6441e32e8464a1ef47ac39050e1823e0612867d15b058d42c61b0824aa12b14fc232508f8cd22c4a845c4e30abd41be09f82faa08b40fc23041679fc2059a81fc8770fd1402e22b855e9fc31f3c3ed4f8780a23d927aec1e304f53d6e03e91989e7702c40698287168f065441fc1010f371f343fa443188621e6c03580691eb51e6e2188f6700ce3d72218c05b00ba017c82243318bca4aa2053c4312115023e0538331011e444436a92d689eb183c0ee4331811e10fc8884263a55203ec3fe408f84c6029c0478f870662015c02d805d00be41bc85891070c3a09dc3f5879b22fd0cc61988b47220d0cc60478f871e7600cc01790f7207e0cc488b8601011e3e1c2098f3b006643dc017903f1fc20ff445c86b3107d0cc61989095011e3e1c88b84130c0213d27f0c331212a023c7c391170826180443288c109eb13d416b84f1025913d61989095222e43848d684f49e77023c7c391170826180419890951e761eb435991f7107e0ff27a0c077245505760cb807502b920fe27c8331212a098c0478f871e823f84837900b03e643840b2883f207d402e13190b1148e0bac0ab91b720153f860478f8702c604fc8708a4703e642c27a0c26300ee01d4858906f1e7b04fc5234f3b84c6023c7c38087219e03ec7f0911100963cec00c807520de49940af8129207d3cee131809500963d0479e92df01d641bc9689265207e4c6408781288663445c131808f037617645a391071e7601dc106826300ea41bc03b90b1011e3e1c209805f0662057c81f92a10e9e4472805d2d1207d3cee0478f87222e2d1c883841300be3cec7f090cf1e7f00c407d87fd26253cee04781bb04c6029c04a820b04ee03b25a3c0a704c6204c21391109027) (q (ReplayFast.packedGroup 6 0x59470b4d8586b6153c8b58d849b87047c5564d85955a2df408f8b7d06c60da47098bad0e3a0c84374831117192e0e2a7855d091e0d6c2ac877709ee2e0c5be8aad175e2e9c38381251c512e0e22e894d1d7e3bbc70b86d5057e2e0c3318b868e5b08c4015835b06da093c2a78e5700ba370c3bb8e751b0a18442ae854f1bf21b54958872d091d37e62ae854f091a4ac26e1c0fb0bd2361406486110daa1cb43228e5f081a17748fc9211010d3616308845d1cbe46740644b6f89aa2e9a4b3c0d903ee259c4c6c17f02f6262613b80f292cf262406c80fb046216a40158ddb0192024436a89670f5e1efc05b845d1cbe10d4934496780b200ac4b38086931307dc0fd8e5c930f11748ba48cb9196216c8fc495d8dca1e62494c4d505822dfa488d1a910491f1e3e38053008e359a3e3cd75008a397a39fc45d145103661b6836301b21afe8af82808cdf0c14931460582fa05ec0b2815f1cba38bc182815281b316a41ad836d049e19bc4c780d90d7e1f1c30289111ace03ec39f89071cad1cfe33787c7122218146b380fb06b60db412785a901b21afc4c7802b02fe05ec494918712ba07ec72e89870f62483c493873e930f03ec015855d0aa6153c2ac8967010e017c02d8e63107638ba4b3c16502c6382471780511076397c2088e6092bb00ac35f8d6701f624a41088e6d060a38bc02d895d010e10540af8e5f00a238224aec5fd0ba61afc2ae85530a9e15643d89273241e2304493862f1bb6103420982e91cc524a62fd86230c2e3984736805f0ba6104c23546478c8e021a488c6050f8e0d6c1b6824f0b5219bc06c86bf131e05fc0bd81c10ffe483c493891101d2356a488c6050cde03ec4c7835b06da093c51946058f8e0d6c1b6824f0b5219bc06c898f0a9e154c2ae8559118a00ac6d08d590bbe47cc3fd86b30c0a36943c7c05d11f9181632486bf1b42177c01591f3235222ec3fd81af002600541ad8369122236fc30b81fb1b5e24a46d983c10c0a1e6437285cf0bd218fc6e582e1057a2e0a302c6050c0e373c3c78db6925336bc6d0835b06d201446cc82df05762e22488c5fd0c5e10542098db31b6e014496c8d9902be36723e3c35b06da093c2d4866f01b2263c4888da10bbe1afc015817b23e61ffc907896b1b2a097c3e3829a9223153c2ae85a9008e123c1ad836d049e19bc06c86bf131e05fc0bd891103821ffc464920f09d2249c0748de8924f097c07b829c9223011c0bf817b1cbe11745b7825f0e7f03a46ed40d9931e39cc2ef8dc703821ffc40187c110b6036402380511b12389c78c817d02f605940af8ed11c9a16840a9833703511a8e07991b281b3371c015855d0a9e05ec2478eeb08ba2dbc5568b1f23f20f7c06c8d890086048471340d98aba154c2a7855901f6104420a80b71e0a3c6479480d9250a46ca337c5a906b60db4127855d02fa153c0bf91b5008a123c3378eeb1b8e362422e823101f628a2337c54f0aba05fc0be91b5091e16a41ad836d049e1afc027804502fe05f48da802b039a19bc11886a31aea385c07d873f1cfe241e12e860900ba0a7490481dc8e7f05fc0be91b503e6059475f46a3846211742ee84e916de2ab45be88cb04ba216c8fc83df024a382c6af81f7082a388a337c6bf0c92013c0228d591b3219bc9b58da48cdf05fc0bd825d0c1201740ee880b0e7e1a8c0798d95093636dc0af8dbb10ae36722d4c35b06da093c2ae817d06c6153c0bf85a9120e06cc0dd91b5122200a424783cb0cde249c11893731b8e36cc6db8da526e209f435f825d1b7e263410186431ab210444c349278796153c2ae848f06da0d8c6e18f351dce3c04493827d1d1e09744c480b31251249e303803903ea07dc6c28f2501f6104402f80870d86191c821466f86b60db4127890702fe05f40d980290a9e15748da848f12ce249c737835b06da093c2a7855d02fe05f448391b5091e06cc0148911037616a41b1937304fa19ba483c5a906b60db4127817d06c605fc4ae8907131e37e413e81b512fa00a2737d3751b8537e64c7817f02f64dbc3378f3504be03a46fc466fa6de05fc0bd80f302fa05fc4b681b500520f24337498f931e4db46e1490792ba16a41ad836d049e15740be83630a9e05fc24783c9005206d413e896b12da4dbc4c789071b85263e11582311cdd25b64b6825f04b63a4a4b6c55d0aa6153c2ac8ddd04ba46ca4b5c17f02f603ca4aec5a906b60db4127855d02fa0d8c2a7817f02f63ac46d48eb51cb22574119848f079200a40da827d1cf24dbc13280f31bc116a61ad836d049e15740be854f02fe05ec2d48eb11b52244472c823312ba123c1e48029036a170c4a58e792642070475287fb0c1e01ac35981dd04aa03cc4b580dd1bc1257672c823302fa05fc4b3845d1d523a841e48029036a16ec9bc83ec922336a4758835b06da093c2ae817d0a9e05fc0d991b50052123c750845d12d224cc0568910920f36946ca8da104b608b49b745a992ba0d6c1b6824f120e05f40bf85a9045a08c46d081b312da00a24b8c643088d25b6118817f02fa08b46d091b50a9e15742478da506da0d8c8af827b1b2a25b412d8669131125b66d2836d06b60d8c2a7827b1b2a096c8b5898e8cdb2a1404345a986b60db4127890712ba16a42a7855d091e457c336496782fa05fc4b38969005125366dd845d1dbd) (ReplayFast.packedGroup 6 0x3912705c17d02fe06cc014804f1c3d37e601683db010e017402d88591c6226346eb4dc39b32057c42c8d9c8c8f191c8214d6d81f636ea6a0c05f25752e8e07c80fb1b292e1e4948d7c970701ac4734b6f812203dc431c49b10c52aae23b86a0931f263c30e86191d31263e7a386211d25261e02f83fc92cf193c9094965877e06924aecea11d5223162f8864a90b305f40bd851902a91f1e2eb85d91d42014c72c47bd8b4214ca39fc5f10866192e23b83ec8bbb1c143b945a982fa05fc8e544bb8b7a1a62228c9291d51110e2f386d7087e1912211c6d10c89071621c835b0a9e1b5c23b87050ee61a5a05bc17d02f60552003c35b06da093c2d480071d6236a405b8ea100a6014470780470056108c7548ead1cb207044019273046606bc6b684330886071475283c300be104c0438aab023602943cf41c590220712221cd6d02fa05ec0af935302a638d2211c0531cb23ac46d481c10ff61acc0288e0f008e35b4009801506b60db4127817b1d52108c2218ea50c2e39e4523815f05d6498c71a4443887217ac72c8eb103821fec11985df035e383c1ad854f06d2108c75284430daa1c143bb8eb905ce0b043b38b8688870f0c758855d0aa6153c2ac88c51d6a173c324860712b9108e41d81c582be38d205bc0071b523ac42d485dd08ba02dc1198e59008a35b401581c523f22154359804f1c1e01146b6817d02f6057c0b28e351d3a498c0aa81f305d6146473c8a471d49071620684150822108c75640b78a9e15741e8848f000e36a4758845d0b520d6c1b6824f016e01140278d6d1c1e07140b28e9c838b071470782d91b862df20e2ce0f07a2153c2ac8eb909ee2dba05bc54f0aba0f4424780071b523ac422e85dd0b5200ac1ad836d049e396405b80550886071416d877725623ae2221cd6d1cb211742ee81c11006084442d91f9081a1044211d19f1d49071622e85dd025a132c1ef885d0f42070205bce59155a00ac0218e0f023e0714401885b016e0f7a003c00701b324a478a40b782422ab205ac09101ee02da003c35b06da093c2d480d9000e110c6be800706b60db412785a901b2110c6a08423046200ac2ae81710a9e05ec05a83d10782177422e848f12ca2ab458f85a122be2eac6ad85890ad2166404880f7130e229c05b840d0f7a1f0422488591af20f7c39f800b09761f4c325849508a102d61ad836d049e16a406c80070886108c118802b0f8e35d40d78051038210cc2248d7907861cfc8af8d5b012203dc05a473f82fe01940348d5b25be358a05ac0b51abd110e21184430e7e24a60bd930c8e7f011c76f44438a9e1574023848f00860114118845d0886387c22e854f0aba123c1ad8369088211245d18e1b081e388c30886d50e0a0b9c1028b8288872ab4021804506b60da40bd811f16fa120416f4423805615741ad854f06d2356402380450086123c6d9898f1b42108c6df873f088625341028bad1b5e0b7c1968b7c8887184422186d50e091cfe6cc8da11b660d6c2a783690ab2372c17384f712511c162f48644884717743648899235222ec6dd8441089236dc20786010c5d001e06c8007084636dc30d9317000e36ea211c00701b216a4015915f1b2a03e42358dbf0c22108c2088db3233a36ea211c02b01f211ac6df805f010e1ebc3d691a90d66108c0fb8da50c1e4a92211cda10bbe263c8f98da0800f03642d4802b06b60db412780fb000e108c39f870508d6214e8af8df488d7017c36485d308261804235470580be0f0c07d82310056024438288531dc6014c0288e6d1c4606bc0e080b58ff61ffc00587c1023602d2429c0fb0822261a382c6c90ba6104c300870507b51cfe015872d01f608c477e86c910a62024412829d04aa1cfc0288e1b12d637b43e28e8302be059430e91871c7e0c14761473f8aba153c247873f1db5214e2e9855d02fa154c2a7855902fe45a48d481c11cc646d476d845d082a47e2396c61b262d108e00380fb046216a41ad836d049e15742a7848d1c16253478880530d9203240d793130ff61ffc907829d04aa25ac6f880591bf1001e11880d90b5200ac1ad836d049e15742a783690e5a06ec0d785df25521fec4b38853091a001c1e1805f04c6104476f8f1d00a20b9c70f82c1154a2df4055811b0015001e2ae854f091a177c95487fb035e03ec118802b06b60db41278007081a108c6fcc02b14522804482894d01560144005811b1c3d108e02c8df8800f177c954880324e61ffc3e080fb0462098c1ed8007016e25346f88ef90846204a429c72d0bbe4aa4401927301b216a4015817f02f64684429826307b6017c02e89899bda262474148538daa0d6c4b3861104620db41278e1308221b543088e2f10a63bba717c6d50a9e0d6c3bb86cb0ece2f2a709c54f06b61ddc2ef92a91006216c118802b06da093c784855d0a9e214c2478edb08ba0f7c5d686ff175d259e2ef92a90ffe1f0430880fb046200ac2f48967016e001c131840d1c161b543224e0b81f608c41ad836d049e15742a7848d1451259e2ef802b12ce382c20684350846098c02f8ef89c17116427788269bf337c44098ef892cf11742f485df0c22253436a89670c8936161db8b9a92cf1034214826300be3b6a396c0d9046216a41ad836d049e15740be854f02fe259c39691b5009e17b40e68201091e2e0c6c2845d1d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x16a602f85a900a2104476f45a98456021c13187af0bca46a476f92ad0b512096055806103ee3c42003c0070c9e01840558f110da21844358836d06c625cc003806101563c441b6835b104a07dc12448258da2179c9818aa523e91efe0be817f088646d40e240b9805a20943df91a90172047c0de46a38aba0db42a983630a9e15640bf817b04fa1a8a552c3c90c2205f40bf81b500520f8c3224a85a2be46ca536c1f71d05298e76181651c3525ae73982011da106a60bd81a89053092434b46bf810e2a1447e45a980a2387a09ace1f02ca3b1a05bd2c10156018478840ab80c2114405b81351b7e3ca46c0802d01f602ac35f896b1d16017447e8809101e46a49398087081a3ac46fa88290b5201440278ee3066239b24b5c3cb02fa05fc0da8623005201440278ee31cda0cc4401927310a620a641483da8d7f02ac09a817d02fe109c35f91b51c151afe2288061026a360405580b7084e3ac46df8df51e52388c77186bf23123a2a35fc3c10122016401681b111fa20243ce885702123922055c061026a02dc1b683631dfa1afc055464782fa013c248411b8cde3922055c061026a360405b8f291b7e11440bf817b0c8e06d40558ee3082225aa055c4511b7e001c1b6817d06b605fc1e485f1236a11dc014824900a2046c055496b96de03cc6fa411b886629b2055ce231cda08ac0d7805f078600b41ad83691e5a0b9c2f182c125522df4552811b0ff602ac0054647816e018409a8f290c0e360402f84511b7e03ec016817d02fe3a2c12e81dd101e49cc04384111dc646d41054135816e1144003836d06b60d8c36b8135049225ac6c481f71ad209f412e82010c8d28ee6d28e931d062dbc6ee496b816e457c2288ba306da0d8c140817f02fa0d6c09a8249036607240fb802912da242a482c27d12d5071601680331b6504d605b8007026a24140e286d725ad071600381c50dae11442ae836d06c645e48af8281174628ec149c2931aa6289c1448a629aa70a141468a2c852728841498a3c947711445d1836d06c60a0400386d706b628ec4b681fb077d28ee51d8a3d0f0a28fa482c0070dae0d6c2a78697120a1dca51ac33902590a4e1498a3497db3c247a18a6f1bfd2dd66d78ec31d7e397402f8a558bca098a482c43f000e1b5c2f386950b7a1c120e2c6d70bce11dc34a85bd038904d622880b7000e35646c4836d06c604d40fb827d04021b5c0fb8d6904ba191e6b8835b06c60efc36283b717d904d66c486d7026a1b5c6b3822b03f635c41ad8363077e1b146c241359ace08ac6c4836d06c635a413e825d0d8a2dd205bc135016d17761ad854f0bb9110e018802d1b4104d621f80070da6179c8f640b7800e02dc555806108a236fc6c08ee3005a03ec09a8e6d0662179440192730886098c1ed805d1bea26347454443881a10442248efc826b360436985f3026a110c2fd861b0c3a428c74580870f5a457c14c44438c9e1b4c3564283809e0a0a14cc6b3114a37d205bc00700c211441b6835b0492110c3238dbf044a1b4c2f9813501f600b43968efd00be0a642fd85a9009e388c0af80871c921eb405b91f709f2261a14cc72d1dfa295402f80fb005a021c48287b104aa483c14c4a5582f60ed42d081a8920b1b4c9284647800e0d6c1b6824903ee1b4c327861106da0d8c6a9444380c2001c6c08611088504d60bf817d236a1034224813523da360209ac40d026a10448f68efc826b10348f68ee280c3001c1b6817d06b605fc3238061026a24148da8249155524162068449120a10542098e30920b35e42078d74826b35f41ad836d02fe05f43238d5b236a0924030840d08a205ec2098d6d1b7649dc0648ef9035e08ac989881320221fec6f88519120a28540488059026a3912030c64702fa05fc0308a55236a356e6be84151dbd2956030864708a235f40be817f082a104c6b68edf1b763c640648ef907921b0c11593130ffe483c14e825d1d0e06d496c80291c8a01442d7c15f1c3d0186323840d08a2001c03085af082a104c52a8db31b6e11dc7c38dc294ab249c3138e0a924f03ec2ae85530a9e15647318edb1e0a08ac2ec93130be21cfc23b805107d21b0c2fe87ff2352386c277920f11763c2414e815f0c5a1d1412a825d1c7e3c3452a8e828b5f0184323840d08a2001c6ac8d891ace1b0c2fe822b0bb24c4c3ff91a9241e22ec493862d1ab63ac46bc840f1aea17c423b83e909de1d3c6c640618c8e1034228817d02fe46d475c8d591b1235d436185fd081e35e47588d5b02fe05f40d983cb0052013c6af8091236a35d401c85d7078246fc42b9199232e36446b184f90c461d2403081091ad218b417b85ae9d7305fc0be91b5036610542098edb079600a40278e1710ae057c71d4eb186da0d8c0bf817b01e646541744e998e7a29bc6f44e8f80b2016c4088dd68c8f24a43234e758c361ab2718c72d1db52aae2f88aaa9c1746241054a6d89de0fa2323cdbb08a22e1c5368e0b0d9a191a705cb871c1629b26fcce1702be216471d4a6d88a22e1c6b68e751c6203249898a6d100649cc6fc8f189ceb017c79f80c89cdf457c6ed4e318c4e15742a9854f0ab2398c79f8a6d00ba016402d8f051d0637b471f922b060a0842717cedb1a82397a323cd6d02fa05fc8da8edf005a3be4300805f0c8d384e2e286989c170f2c705815f10b2) (ReplayFast.packedGroup 6 0x35b479848ef8b5e12440038057001a114451b880f24e6021c0e2802d005e23bc6cc4a378b5e03cc240849114120364327800700ea01dc6b68a371d0638fc93e8f0c946f001c079807500ee3a1c722889f1e412826003807704aa3be4003805708a228246df8e8b005a183c94e4a09800e015c2288dbb1d0e00b4336907289233c442098ef889030364327800701e601d403b85af00ae003422886d3146e28ec77c849104aa3ac400380570b5e03cc03b80750d723be42db84811b7e3694493860120e61ba43598dcb1172175431744818d72001c07980770b5e015c22880830aba153c01680870f5a1ec4359920f04161204244844714d22824059829d1d5a41cc73c448188a229c400380f300ee003404180d902f6083c52f92e70d0e120252fc529104928ee00380f300ee006c00e808301b2173c2f9820a946f036436986b90c323be406c8927005a28dc72e8e8b1c92227c7984a378bf6104c6a080870f5a49cc8fb88c10c5e410c2ea8e45113a39dc7798f4b02c613bc76b82d92695249e6df8d9d1b4a373c209889e89331acc8fb91a3148d12462df92b701b103ce2d780f309223bf46f68ea51b6e03644c783db0f5a1acc3e28e83000e003424c864f0c3a249c77c4a199432079451b498f931e3be224ccdb71bda03647828ef90932263e20684151b0a3b6a24cc0d907b649cc460873d0e7e3b6a248c0d901e616bc0038057001a11445b784130c0228ec03d8491005a021c90387ad24e647dc460898f1bc212646f88dfb0e7e3a6224cc07b1bae1a7424c498f800e01ec06c849b09323914726864f0c3a249a24cc0570036227424c8a5f03ae263c06c8edf1e323c8432788a3080e3c7252fc1d7131e003406c873f1dd6193c49344998c02175c82192550eaa07cc3668e9c8923180420980d902e2350c6ca84910f5e1eb48b491f7243a0ff424a84991b761cfc0e293071b6512466ce849102c636ba51dc007001a036451d81c5005a1cfc6dd4a3b8106001c04086010826015c228817b010e1eb435991f707fa13e451d8a5f1bb928ee2098601000e015c22880870f5a47dc1fe84f90d660d8c1b6827b010602040bd8a3b1cf2297e52f8a469477104c06c87c514763a1c36980f09dcf175c8fc4b6f800e015c006845101b23ab46df8df5005a397404387ad0d662dbc724807b1d16183c4524b6f9d5a37d46df80070b5e020c0998b6f01013ae612a86b696df03640068e5d16de3ca430e864f1e22249e369844383ca1ac2079c5af000e015c22880d906da0d8c2218911010e1ebc8d480f3124e079413d40f39dfa3a9407988991cc1249e0038083041607ac2288057088603642d78911010e1eb48fb89271d72382c6a08dff1e7e1b0c6e34eb98106036432786b10d721b4c6a08130924f001c041820b03d601ec2288057088603642d78911010e1eb48fb87af2352006c7568e6d1b7e37d4724833104c62dbc44e8ee30bc63ca479891af1e59244690b8007001a24444938eb18826397672e8f10924f103477e8db7082a3be476d8aab124d397620984110e7e3b8a705cddb14de39ca6ffc9111d4a37847568eb50bfa370e24d92068b5f001c041807f0b5e082a20fc41f1189191e30488fd03ba09946f045af86c6001c03c836d00fe09ec03e8057001a114404180d9041e16bc6c48d910c8e3ad47508e791bc23ab46d48415258d191e3238dc31bf637d46ee918b1bd1370e24887ad24e61acc4608da1115e4bb47944da19d163a4c39e8e7e9b23107c6c24d898c9e186c36986b08c8f03642068d851b22105471d864702be385a2d7c083000e01fc107807d001a11447548d89081a020c06c8d911ab6391498284f10b5d3646724864702be388a6c4c00d00ae01fc03e807901bf37c47228dbb1d0e1244016809104b6037a248c08707b612426c2c4770f6535e651d8e789aeb11f49164d7186b6153c34b86950bde1dca2e4c17d02fe171c2e480289adb18643584d69808604aa06fc0df0f59292633688a49447288c0598a489acf1ad48f94d63807e4bbc42e87a123e511e602684792459357e1b6835b02fe0304062804b049535660be817f036a01fc0144d53808203023fec5e5007e1ff48f94ba3849616ae2ae854f02fe031405f804d090d050602e808681bf06c446786b303ba076406f85ab0282002a552c5d30c5d29de03b8a5584fa03ba510cea91e3223f474349119d5a104c752490b90960ee2482ca77141d23be0be92ae91b305ec0d2482582f6069a3dfc9110539192e12e922111f9108e2f386110845120624081d48b5305ec077445b88b61f4a228c5a908a2192c6ac89291ad912460be802f088612446cc464b8b5211440bd80fb261a35f22d4c451000e01b44948df101ee36ea21bca19146d001e0bd81a70b42001a030c5f1008e10dc3254007800e01841ad836302f607e44b24135824623ba079c55d0aa6153c2ac8db70456398a05bc64f11b102ae1b68363120901866dd845100c203dc8af8df080c3457c7438dbb000e11441b6817d06b60d8c0bf827b1be2096c48589090052011412480c904562882003c45106da0d8c0bf817b015602dc6be8ef91ada001c78c806104fa3a1c079825d1be2126c51c4061815635f405b8ef900be1efc2288d6d1b760184788817d02fe06d441280c903f63b1c09a85a900520f2476f841114a9)) (q (ReplayFast.packedGroup 6 0x17942499183038601240918e228237000c0798ead02f616a41e58d5900fe0124711864b02ca1814765805b0235192e07c88528c0b000c0798ead04de3b8c2d483cb1ab2012c73685e50066021c3fe87af044a45a48fc8459018916a606c817f1dfa16a47368245009602fa2d4c26f1dc605ec249800d0092388c2d480f9244a37d22d4c5e500be00cc06c817b010e05943d787ad1d9645a48d491f72306134c0e184cb1e5a0adc2f787210dd23cc444e811a892703646ba8f1084df03640268171890648b2001c0f3010603640bf8003079609bc0158033006200bc6ac848102e2031c35f8245026109be00180f301b209bc2d484930d4616a41e583f31ab201347188ede892703cc001826f079618146ac804d0092012c7508eeb0d86124a302c0f3000609bc2d480d902fa05fc32591b50d7e032478c8ea91d0e1764302464b9cfe457c02e8ea11bd203e432580868d7f17c4919464b9d4225b432545a981b21204006922c84df000c07980d904de16a4006805700f235d475487c71d0d16a6137800301b216a4351c6a31d0e017435f875b22be1f1e6f880f90cda22ba3adc0d90d470db41b186a28d7f03641b683631d521a8e4b98d888b5309bc2eb83d101e6020c2d48ea90cde012c105466f9aea03622d4d15f12da16a402c864b01f2021a325c7ad24e61acc46090731b4116a66ee85a90c0b0174473426f80060f2c0798d59009609bc302807f01060db41b1817b22be0a043f58211066e0692302c07f131a1cb475485fd81f237c224bce0f01f2374a137c0f300060f2c6ac804b009201fc2eb80d9092e09bc7078e091c3e1cf423e8e270c9e26343698dd300b21ff41128d7084df000c07985d70bfa1ebc8b491a9230601fc1e58d590096175c13745fd87963564024804b0bae125c311807f02fe021c0af80590bfa26342d4873d25be38d22fec0591d1e37c22d4c55d0aa6153c2ac8a84892f003445d88c122d246a49399183010e016c13788591c0909be1378604892705ec72f8e170bb23bac2fe862f117646a48f4815f1d7e19bc71d426f8246070a130c17b244905c672f8e170be609140ea82d7041d000e079800304c205c401580330d4603620b8c08301b205fc0b880c11aea02fc2498225048a21741378130892711642494479848a02fa0b8c0d9001a01240b880c508b211e48b484939dce12020b8c04b0092013400680a30aba154c2a78559044a11e48b491a91132398c72f817101f239ba23cc47902fa05ec3d78861010e03e4249860107fa13e48af81551ba6057c6eb4493a2be37b223cc17f02f6017c02e8059131105c62eb83c102e2017c3008087240e1eb48fb83fd11de1d6c3ae8d49035e1e62130cea500be03640bf85a901b2098423c426f8f422262130c6011a9a028c0b8804d00961f1c7508e5904c2031411288990ff6200c8fb885b243a0ff48fc844b0b164c1a130c0d908fa3aa2001c0f301b2000c1308ea51d6a017c23c802b04dd11e66ba8ea884df18046a680a301b205c4026804b1d423964754847d018a089444c87fb100647dc42d921d07fa125c249930684c303642ae85530a9e156407c826104de46cc78c84911ae909be30080d90d8609bc240922d018a00ac026804b044a397c2ec92c484df180402f80a302e205ec019873d0bae22ec45c916923ee47e490e83fd08b2125c249922d260e00349128d4484c303647828ef908fa35d423c80c50056012c76d82251cc21cf48d88898800703cc0be817b04c206d413780030d7e3c142fe86c30c961cf42eb88bb118245a49399183010e132c02b805b1c7e054c1828ec302ca4ad470d464b81b205f40bf8edb07920134014864b00ae49b235fc0a301b205c40bf805f0c02481c04387af0f5a49cc8b491a923ee23041fe88631aaa24444778eeb0d7e120c44c8225018d23be2c585d711de47e2488cd550b16028c0b8804d00963bac73985d725de23be22592f690c70364361873d0d4601340258e2e8d4712049164003836a03640be817f0056000c01980310d7e1b0c32588630d4601dc01483c91c5e0914063847d1dbd192e2ae85530a9e15640bf8e630c963b6a35fc17f1dd6192c73946a382fe37a43258dda84df098407980d902fe09bc6ff85a980561a8a137c07722bd09861b6836304fa09bc02e82611d4a3ad447185a91bc11a8e01980311d423964325c4830b5f09140634491801a457a130c26f00ba03cc0518171092235542d7800d0056012c0438e7304c21a8a2d7c0d91aea3c64248c05d01b205fc36188fd11ce192c40785d7044a49cc043802b018e120623e84831dbd09be07980d902fe39e47418e930d86350472b82450096031c23e8e8681e703640038451001a015c2d780f300ee1204248826f1cf2369401680871d0e49cc460873f1b4109be00380f300ee120406c85af09221afc03a88ef038a00b40178da91b6e36744938dc71b322e0c0b185d51b5e09bc6e548ef8c06001c02b800d08a2036404387ad24e61acc460907311de097475292071d521a7c39f90431d4123be00380570c06114404387ad0d6644c417591f700ea3c14726889f07fa3d1c27c873a8d7f001c02b84511d5a36fc7458f29005a1afa248c007001a24442488e5d1df91246209898e890324a424080d90c9e001c079807500ee16bc2488a0911de3bf47458e49113e) (q (ReplayFast.packedGroup 6 0x11dc34840358bca358a001c003006a01cc2178262806b000c08d826312523be4494806d006a37c2055c6190d6d00d608d80ab12523aa41b1807106da01b413d806f00ae098406c817f02f600d421b845107ba02fc06082991dbe089422c822e806b0f0c06c840f1dbe3a1c72285f124060f740d887c509e236ec40480351c3d02ae49480ab1e21098e1698006823702ac001843b0882098408d8f1084c3003402080068237098406c817f08f2046a130c11b081a05fc0608459017e089476f822f8bae358c064417180d6238a08dc089000d000e0018b8681e700fc2f291f281bf1a1c06040ab80062e1c1b1835b02f608144b2400381b20db40be836302fe000c05580f301be103408d8261036a1d6c0b882630dae124c1e483dd0052114403b8281045e097c6f8426381b202ac06f811b0006098430b840d01e6179c1ad836303ee17740fd83bf04c607941b48451242e0a4a1b4c40d07ba16a2131c40d000e172434883dd08fa124a130c0d900061d6c06c80ab01be046c13180f302e2097413042639d06104473f873f1d0d098606c80ab01be046c0b8836d06c609f4206892909260f74228822f82f603bc51c8df1038b126c77c41719e0a1044775873f1e31046e07980ab000603641b683630796356408d800708a201e413d81c512da290208dc11b00f2098208dc0d9079602ac6ac800306da0d8c13d81c501be103400192f3079602ac6ac80f312da0d8c1b6827b01be10341b4811b1d0e46fc18c8e451e4204c617b8be6823703640558d7481bf03cc05580d900060db40be836302fe037c36b822f02360f2c6ac8429250a09ec6c4896d13062fc4014805700fa35d41b1836d04f625b44c0898508a2021c3d787ad0d66233c362855d0aa6153c2ac8dc71d2646cc42f8e4c8237036400180ab01be08bc36b813101e619bc003845100ae021c3d686b3023601dc74188fd1cce3c1208dc5530262153c2ae855901b2000c05580df02363b6c3378db701e608bc228800700ae021c3d791a90662398c3d686b304c63c143238a6c81bf04c477c80df086a09841e580ab1ab205c402e80591bb905c61b183cb015635641b6827b01e610d42e480df00060364971861525d605c221ac0df0006036497183cb01563564079836d06c6015c03c827b02e2071630a872a82e317f476f8a21006619b206fc13101e602ac003845100ae007477c8d5900fa01e472280df02c63b1a098c003026200b40178171038a21046cc417181b202ac0988031006610d40b88e5e886b0364055829982fe11e2117c031006605fc08d81c51cbe11f42d74131815603641178d75026208bc02f80f3053210d42fe80870f5a47dc6f88a6f1e3110d60bd842380ee489214cc36d06c605ec13e80ef1be21a8c7434131845e03cc06c80030bce193c36882990d221a4c23e8225048a04c406c848308fa1844368864f0d62095421a82770bfa108a21ac0d908fa116402f8e87090213d48a192ee8263020c098429981b208bc05582988847017c3fe8ede853305fc060868f017d08be06c80030eb608ba131c6110c9e1b441b6836323de1844368864f0886001a117c22f00be114404387ad0d66001c079800308460a6403d84350b46181c6e38e4d04c6058c4b54435a40e10d421f8f18886b126c21f8df08847017c22880870f5a1acc0038077084623f421f8e868847017c22880870f5a47dc003807708460ff403a86b31d263cf472644238c0e183c749422f80be114404387ad0d66001c079800301b21d6c117842300ee2882211c451000e05ec14c8a191be108be06c80030eb6017c22880870f5a1acc07980ab0dae046c11782990c2e017c04387ad23ee07dc70587af23520fcc0fd8b750d4e1c145f6429987e635e44b684f4845f001c1b6836302f629da079cea9000610fc06c80030156046c7508033045e3a94079805f06da0d8c0bd829908b211f422880870f5e1eb48b491f708464bbc75a8e5914de07dc52a8de08533036400186d7096d046e21a88c481e71034208895c8157000c06c800d000e013408d8ea1015610440798ea48157046c0558ea5045f000c06c80f381e63aa2055c00d000e012408d8e0f01b2000c02f81651d3a07ec3ad8e791d6a02ac4718de08237003400380490056000c06c811b053208bc325849103f6298c35f8165001a001c024802b1c4e125c6e986071b851afe7688de50c0e1afa25bc5a1096d08be00182990c2e08bc06c42998532046c06c80030eb60034003804d1cfe3a0c208802b1d2602ac3038ddd0d7f03e46e1429982360364001864b05321afc3adc6d11ccd1afe0eb802b001a02ac6f886a380ba075c07c80870f5a1acc5104299801a001c21f82988c970034003804d081a16a614c84939dbe104477c42998dae11f4258411b8236000a137c1230242280a08dc00d258103ce30a85e70dae10a43224003810603640798003081a0f7408d8413082a356c76d866f001a01246fc411b800603cc06c840d07ba3b8c7888d7508223bf400680491c46057c42c8e48800703cc0018ead04de3b8c019811b1d1616a477e8493001a192c307805d010e124414c87ac8927000c24980f28b53000c07985a9001a124a2d4c3cb000603cc0be817f0b5239b4302c1b3009600a22d4c0f30236000c7458ead00ba09bc77180330c96021c3d791a922d2) (ReplayFast.packedGroup 6 0x89e16182270c151da66468b0f178e25cc3f3882d015a2ac42d38f8723b625ac6038bd50e020cb408f8f470ed125ae4b987e9102e1f3405683870b4e0a1c4b586431fc230dc0428a0918853f8614380ad0b4e047c3b4832d1a693e1e1d58fe092d70a1c10a896b0469036e0f180db1f0e4cd27f0c3bf06ae0d643378f87832e151a646cc8d178d3d762d38c569e971f7c417496b837625ac1084f47870e4d044794c8d8b4e315c7a38bc5863e0cb46464ab186360cdc7a385a715622e3c5c08bc507023cf408f82a50e023cc27a3c5a718ae2c3c1c389730fce20b4136cc8f1a6a0a94380811f058d09a6136834904d13d0e2f6824c9e7f047c0c04267874a099a3b4cfaf0ed2405a79ec57511313cee1c0856f024a061279ac7e7105a0b0a41bc1450b1a0bec41b81929e63458c16348f191e2449c44c48f38aea0e24479849e9e5b008400980c09e53323c69a87291a513c9632182109e3b18743564f15a44a01e403684469e1b00340954f0980a20b7a782c4b31f65030e00b800d01853c060118015017d18d6359840d0c693bf66c787671b0d3be62f786989de742d483a82331f5d108e140842304f93bbe2f986929dd7079c13f4ee38ec64b3a76dc14d028e00a276bc3a314413b467688fc70ea63f7a768c7470e8a3efa536c76114d93b2e024804b05c9026e04d91aa9d8f3dac7f980f51f653b0e0908f8e9cef02b492245a78b4e39da75fc6e922a61c6a75ac72920dd2076262855e84cf44b440e818f04ce04cc0eb830e9d631fcc756c7dd02d523b616f85f705c5066e0cd88ec93070aa44c14ea9842a1fda752c209042201c48c34847908e1192750cbf504713a762f9915c9d3305446ff4e9386460ee2747c617230d3a2e026924e9d0f16540d04d9d87560efa282c5430a0932f66ce8cbc9cef39dc0d64e838ade048426f4e7f8fce1f740b44e798b2a05440d04e77834e0eac8c247f78d3e1fda739c6210e7123ce3f688f29bc302b46f04e6f8bde17a436c42378fd2205c11b4d9d9b3a34d2736c53d1cc7221c26d4e6181ae040272fc7291cbb12e42fec58d0bf9396689181049caf3f840b74e458ade3912726c56f06f6391609081849c7f01b4038827a9c770e4c71ac3391c17382c1df4e318d0a38be85883be9c4f048499e4e238b82171c3564e1f8d0a1b6a70dc0af0305385e1c484789bf337e43f94e0f871229aa705c3ab034d38262078f769c0b0ce41df4dff85520c3a6fdc08502d937e63ee816c91e723cc3b540df81be09226fac6390b9d37b62ba86a3024237726f4c6130e71379600780e89bc3127c89180fc9bbb499499e41678712059c5354ddb90661f8a6ebc06f02b1374e02082489b9f221c3ed4dcb80e2487a6e3c04305c9370e1d8912e83a71a040e948db843a092a386c8db0e1936fe1b382e69b6f0e546cc4db38fca06026d7c1c7049936a69928d049b4b288406a883e9b4308e432e86670eea33ca6cec7871a65366634187749b2b1a1c1254d8986f611e26bcc45d21a135d61af82de9ae31a1c91748198ec608741b947a78f4e20626b6c41321ad358e1d281949707039c5c1498981a60e944c44d5b80ee03b26acd33b17eb205c3f44abb957611e45fa4d558e360b8a6a6c58f23c5352643b9324931f15c4334898e9a8b193c1254d43827e05aa6a0c0a3093d2fb61098372967f0d9c1ac836d167d2e0e072802896eb0ab437a485182d61f7c42842ab855600a22cfc59f0abd2dbe1c9912f22920ab42e747f791860e943fb464780e2191a2d5c54f0aba16ac2464b3fa292479c1b94aa58c861b6a542c6430dc529de0e3820a94db0ab41b94a1987262862531c04d07e1297e00f815894ab1ad40e14a3b8dde173a51cc4bf09ed28de04d8222944303542c781949433092c165c2cb06e5282606b8102931f02c4992498d843a4ba24c4c58d03292616069813b031d260e1d78372930334dc65e877d1a6925ce2ba934492db0864895496b81060412424c9110db509ae135881d10912596154921a92bb071c10841d38726074c493c2190495244635486ab0b9d23ee1d28f3a8b530ea42d448f98c062a92477c38526c1238e2b184da918b103c8f042618baa0982117c5e3045d04d61c18134915f16349b4489d8b024d2244cc38121c1218e1c9925290c301d4985485f80ba4c5217fc03f22cd044608882fe8ebb018c952410b82ee042a326c75d0c991ede0bb87b68f2f05e43cb409382f2024a3dcc1790f7121661c28704893f0e2424f44f580d613d2269c03d09a5214e28d91d48843014421047fd879646fa3eac0691139110e2f984428f8f0e44997479b80fe23ea395c05311f11c162b993668d7f15cc3f293668d631ecc1ee82488d4715b40908389030919be0f1924c8cdb0de414883b88c9715bc9a244798ae611e2323c06d04fd181e30285cf0ec20ab4897460583ce1aac8ac45fda3ba064a2eec1950f36040a2e4c58d027a064a2d7c29511d116a689f83be8a8f0eb47ae44b7889615ac2a3449f8aea061a24bc573015e04043e487cb225a21cc84a8194890301dc91a447f8d1e1dd223cc0af030d110e025824503a910de237847f0abd10d62c7849f03210d0e1a283430fa910a602e907286d301bc8db4363827a04fc59f429982fa05fc30242938a2e1cea131c64f1ce909862ff87450c6108be16081c28237)))) (q (q (ReplayFast.packedGroup 6 0x386a5cfc37b173d08be01d822ea53b0e049ac4d31856634c2946c36d000619741ad824ea50b00c4064414380ea050a35fc3850d7d208603e88209a3705f468d52778a3248aa936c39d07362f9a934c2e126120b7a929c01f025549461c28186a49b0d541894b9f870a2e7a8fcc5eb23f1491685d8f6b082242fa1cfc39f0b9148d603d924a9ac7034c6b1522d9d8e03e407b8f50a45701f42045221802e003405f521f8c46173a90dc04d07d9298e2418a62a42f0a1c5d0521185160a445bc520986be0d541705207821e04aa8fac1b323e92e7e1c48b9ea1171fac10742ad855a422a4c1c17b130548062b488e8853f097414f51f9809a4bea8fac1b7049547be2f98698a3db197400151e9845a08ac7eb51e78bde4a3434c429f8c120a7a8f0c5eb25f547760e6805105c9476e5758ca7015e299a8eaca3314820a145334e13874e0ea43f54ab78ad215942b18af08b6f16dc7094a978cfa1a0c1f8495b83662ada484c0af152d01560e680549207256c48482851205256e148828b12b512ee2d984baa397011c1f651bf8ace15a42b28afaa1171c4c47044eb89d6422a8d7c5670ad2158c5834d799af2436255bc1b5040d25364a680d8953b17c41f44a638be2298a1bec37b06f20df455b42d1816202b454e42cb85a20b2a554c0af15512fae1438bea8557452415583729aab16fc2d9871a88d700b407d846a94bf23b46aa4a53864e294a2e5c01714bd16e62e585b90e4108de0598667046e21625eac0b30cce2f528d5c57f23be1dca8d1c13d1d6217228d0c70319e10bf61b982fd04f5465609e8df8a31707a41075189881e0bfa8aec5e722b946162fb871ca2eb0cdc19c82b4a2cf173c00a81d49bcb01b46f2808ca2c717cc0ea4fe7863e3f9a8afc041245d2ff60078bfca2a7003c00680ea947744e451d855e892f0e940698496a29f1bc415a4837874620da8a1c57f22d5063e09d818ea27f02bc72c8478a25f034c2ee512786ee0b1a472c1b111ca076a867d0cf1eb94386261855ea147030c16950958c3e480283cc7330a4141ce4478502a0df01148f84fe182464cf27c3c08501fd3d761c1876a9d4b16cc2f98ea49e9716fc94b4f479e960b1a3d3c7a704713cfe41582c69e6b0c7c1634f31a29e0fea782c1f3049110160e484049d5b0e5c1b94e798396093273bc5f50e4137d631f8df49b57092432785f30d2133c61c08cf11e7536a604e84569b43007c00c80ec9b3b114c2af4d49863e0bea647c703267932361098248978b458c44c4a6b8702047c79a8898880b02f41244227835a089c0d3426d8de6131415a422794d6089c1c783a904da1d7c2d38c57161e0e0410c817b15620dcc5e282a3023e10146798573015e11e43f487e710ee20b416181bb124e19746d4440587021a3c202824f0dee028c646426d8b4e315c5878ab1191e0c7c1364d3585620c42699c1e3075a4562698c4c70de9346e3b082b306e5346600f80110181341600f80c098130a3c0804a6b94d6069a23fc39708fd29ae53581ac978f06cc0da820894d73d745878227178e29ac5e28225070234646048c8f1a6a341467982a5023e035c23c8573015e112c3f487e70f9a21dc41680ff08c20b1c16180850e060bfa68cc227071e11fa678c1251e61314e0e480bd049929ae2d38a6b18ad2f1e1138ab1871e310a535cb0f044e0e3c62183ab077e0c6c136c11f070234dc136916314d52276341876e844f089c5e347698722310a17cc3c305f11c166a487e88a8b0f241e68f01113914ee0108013017d0ae62548a84844f06b458787691562169c38282b918ae0e448c0831b015a0e1479f87e7105a089c69a811f068e0e1416386f70e061dcc2bf8d1a844f0e1405683911b323cfc3f3882d0fd221dc8c0831b044e151429d8cf3023e314c23242278722310c1c280ad1b323cfc3f3882d0fd221dc3f191810636047c056838502e6314c67882a5044d33c66378c75191715cc9924c538cba08b43b886f705910ae63b483910e0a36640628ab10b4e315c1c880ad070a169c79f82b90692367215cc39123020c6c05683850b4e1f9c41682b9069a047c1638f8f0dee04b42bf877285731fa440b87e31b560e140b98d330572182a382c38515620ea43b483910b4e368473b829518860efc6298cf119160c6c38282a51a621f9c08f882d058e1bdc38187730afe346273bc7691562368406280ad1e0936861d48391015a0e142d385810ee61bdc62b8c43077e323c18d82a5023e3236798818098930e443b94ab19562069a621c3a7066e0efa61ec703058d301e30a85ce97fb00340764ab1956206b25fac3af1cf12f569948bf50e092ac65e38ab1161d2aee374934b0e712ac63b483911562366406285a7070a310c18d8c3d17aa2aec19b87e7023e301c5f0882d054a0b1c37b87030ee615fc5fe4c3d870a39dc1c885a7050e08546998da1187a04843828c49191a1fa26d0c5a7072239dc14382151b3b047c699c38503023e3c3f4812d191b205c2bf93390471310e3b483911b392ac65878769181202b42d3828718ae0e4410a83851a66047c0c087e9102e368215cc2b904690be6035907909e9075e5588546831f0e8c419912d05f2063c0eb80cb04f530de06a88ae95630d9c33747698ed2069a504cead0fcd1da63b481ac92d70e6c336409b84e6026a3b4c7691a6d) (q (ReplayFast.packedGroup 6 0x23f42fd81d91d723caa000c40323ee1acc0ff81f506ca0dac0a18001061e0da43e2860307de38e46ec842b1caa0bcc52381db1c82097421788131c9d10ae18b8e4100d613d446588fd04aa13e494c8e4e87df180c3b18067211249f40ee88fd1da63b6412a80aa86d307d41b5836503fe00041878403028647dc02287611c660da43578e8500d21f541fe8e9b09f21d0430c92c11bbe01b441a8e8886d30114039842f011900060fa81ff0806050c1f788bb22d200042fd860306d21aba000c1f503fe100c0a186b30ec2000421587c503ba44c412a82eb17ba2fc430f8dfd8a3e1d025f8d1f70d6623f489882eb03ba09543e2855b0ec215442a6855717e21d0430c88d723652fc627c83fd11ae37ba5eec2eb03fe2f7446b8de697bb100c35988a111ae380a215c1f520de110474444258a323d6a1b4c36b06ca07d40ff831706220f2c3b187610366107c2e78e810bee3a5c2698e0d0a320da2000c425062e10940fa81ff0806050c3598763000201ac5ee842b17e209740558f0697e3076c17588d688570dbc3b0836504aa09f40ed861905d6146c3a0400183ea07fc21280010806050c1f788bb22d20dbc1b2842b04fa186420f8e811dce186420f8e811d0a01946ef806f0ec61d840d98197244a03ac3568da70046244422e85f31d2110ae7428065234e377a212c1f503fe100c0a186b3084a10ac5ee8e8500ca377a5eec7c500d637ba215c36b06ca10aa4bfcec500d639f2212c42511cb0dac1b281f503fe10ae1888804884b10940fa81ff0806050c359804508561f1470182f31bcd10ae744842b23e110961b5836503ea07fc188840302861acc3b1836f084a09ec472897f0f8a09743048dfc92ff1d8c6ef825f0c123a52472c1db11ca2f72212c36b06ca07d40ff831108061acc1b7842503b6235c13e881311cb10ac74446098c361ada212c25506d60d940fa81ff0622235a0a1c6b31cf63a7c8dd8e3702863af41798a471d4e10bc96541438d663a7c8dd8e370d660c5c28d8ea709ea291c12a82eb25323adc0b881431bc5100e0ff81f504061d7c42a88b908063abc73d8e9f0c0646b475d85f7084a3af49418ea322e6175c265918309e600f470844258c0646b475d874d0c62175c9418ea2880722e40ff81f5040601141f78e8d08063bfc212889f1c963c4c22091f0884b080c0fa81ff11720fbc74684031dfe183c03581b31e6610940ee880f10ca232c27c897f0c321824472497f9d1a3b341b7836506d609f479581711bee3c4c0778197061e392c178844117b923963b1876106ca0dac3a085cf061e3b341b7835d06ca0efc1db897f239209ea304c20303ea07fc45c83ef1d1a100c77f860f00d610940ee880f10ca232c27c8f330ec216cc39b442584063ccc0fa8e8d0ec6095412e80ab1e55107e3b1876103660f242fc85ce8807080c20183171e65100e10181f503fe100c77283c107963a3476687630ec20d941b581b30e4e18341798311083e173c2e885f30bee3c9c79787470dce10947958eb91d1a0bcc306807303b6203442292710e5d109612e864911c9107e74682f306de0d9430d827d1e5609742178bdc88070f2c7468ecd0ec60dbc2ad876106e215441b2854d06d606cc2fc8425212a173c79983110c360bcc13e8f2b04ba2f721f7c0450ec6156c3b083710aa215340d983ef079618242fc90950b9e17ec30d92c5080646b420f874d25063d3220fd1cf1e6e107c78d46098ec6182473e8ec10c061cf48218ed30d7239d2304c3cb0ec6156c3b083710aa215340d98609212a173c2fd861b17e23bb477a874d239d2fc62eb873d0c621d347a448eb9e6e1cf477446098be617dc1ff86031d223a5c3648f9287ff100c8d68f3887df01143b1860917e21abc1ff825525ae23ac74092cf208618641f748eb91d64c7c76e48eb8ec201ac27a880f10ca232c27c931f0d9a23ac88b8ef4a5af1abc98f8ec087ff1abc1ff8ec125ae410a357c6010c063a121ffc76325b218641ff86aea5b34b6498f8ef4a5b31d3431992d78d7203c2967ce851d023a6c3a6909097e301143b1876103660f242fc85cf0bf618645f892c59db24a0c1308ed497e3100c8d6843b25060fb479c84771e3d18261b7836504fa2fc47628e851e0e182439e91ad1dba4a0c7854bf18c022fc476991ad1e8a4b149418eeca58b1d548484bf18c02473c361873d0c5e17442ea8bf10eaa3b025f8c6c3258a01ac12e88fd101e219446584f908764a0c1f68bf11e3e12ac29852c79d9e018476452c5a5063a5a960d1f70d661f1474a8a6f1d094aee77f8ee50822360a954c5d70baa3bc290cc60f0eba1ad407951f3845a47ca8fdd27b0f892a3600b845694eb47ec546866914e947ee333866514f142462eb840f24a93aa6308861d041515f62be909109ed1f0e0908a091c891f0606e8ea88b4704ec8f1831f1d6102d62f291fa806f00dc11580b501c21f0c2d18803255103863ae80b50f82202a048c09104ca03822edc02d0bb5232e307921889d3117401c88cb09d1437606490dd19cb0b0480f480786aa0d5c403879b061d2ede5db866919c94ae61c69209077d47ee8fd83de9e1b00647864e2f871e38ba95bc183256322042cc456387221dc228ac5630b0a145499e52af9c1e4b6c0c952ad87223662952c61524b9446e06e911a8fef03743fb4e1b8ae6) (ReplayFast.packedGroup 6 0x4b546e0413180c6080478940e180c608040008e8d1d5e0dbc1b2840d01c24aec789840304fa3cac12e8e8d06ca0dac42b87fd1c960c640988f3288071d8c1b783650c36204c13d86b681c3103403182010002360c7468eaf06de0d742fc841f22c21ecc2fd845908063c4c27882531b0a370446e8f27049e08c4070872b1bee0cd4402440380c60804725840d22c208040008d8309e2057c71243efa5aa1cfc12742f38b4206b215fd1f7119613e49454143a5aa3c4a048c4cb247d018e0a186fb0e5e203403187630ec206cc048841f1dca0f0415f83cb0b9e17442f985f703963c9c79782f30a3e1cda179ce8d03620d943af836b06223ccc30682f318d21d1c37392ab192a2e4433085b0857f050c3978091083e3a340008eff25760afc0b8c7610e6e1ce427c82eb0f3d024637d872f02863a3402e80630bf617042d982bf0c3e186477f8f2b0a361cec17591311016499c0b88dc1012237dc0cb8325a336218217ac001010e103495d816505e9024602e80f5093602420b8cf2b1dfe00041928df702e2103495d82531e250c9602581b300ea02540148edb23350afe39781431d1a20341b2836b0622100c7994143901a00041b2836b028618e4309863b06220afc1ae8365077e337c635875f064a32743bc8c9e857f06cc2f6817907de45841b5836506220d741df884109de0b8c21f874b080639ec7068e97076e0afc617443f9d7a38b47a683b7057e1d4461743ef86d60d9418883ef080610fa0a1c1b30bda05e437d880d00c61d8c3b0836506d6107c2e787271d0a211418881431e1d21163b088e48e4f1c9c20888450ebe27bc4fb877913f91e7e7f788ca8e4f1d8439388e51de91c9e3938e808df71cbc4068063000206cc6c185ed0f3e35ac6b7836f06ca0dac30986110622364c13e86fb1b151e7e3b187610b9e1e7c6c988e58a361cda3cfcd6b0e4f0d941b5872705e60c444d541798ec61d841e58c0682ef05dc0bc8d4b03621e7a46ec02d005e366a44dc5f90ec21d7c277872305ba0594716480d901a3b0420f872f1d9a18e4309863b0c223a7c76c91611da613bc76a86c50e8634ea406c001041e00046b9880d1d8a104473e836f06ca06cc2f68e9f113618ec308827d1da609745f9489b9d3e39f43b1836f0ec20d942e7889b04fa3b4c12e89929137388c422c643137920363b1876103660f2c3978ecd0bda301a397c0010c4e083a24cc60300ba126445c46af82c6392a295c413082a3b7217ad16109e23892178c5d30d7618b2031c36b06ca0c3c000836f0aa2155c107806100c6184430a827d0a420bd476c8e9b1d7a39547a482f10d5d0bd61b2836b061e14ac17a836f06ca09f47538e851e0e1bee17986af84ba2f9a17ac36f06ca09f437d8e3305ea1aba37dc2f30df6393c5f3825d1c6d1bee17986af8a023222295c36f06ca09f41b5830f1d3e39f471c8ec51da60bdc28088e488070bcc3a58c9680c706cc1b58365061e000410785ed00c21d8c3b0841f0b9e083c1e5836b06ca0c3c03189bd07de100c21fcd931e1e104477a440393560bcc17b8e3887df35ac74284111d01018e1e5836b06ca0c3c1ae840d087e018c1df83ef1cf638cc74d83b705ea26921f7cf2302870bcc4d540639cfa38e4762889f1db101863b08de8800307d40ff800100c6050c1f7840d008a0d741b583170a5617e420f9161250613c417181d500c23b145ed8e4080c30c5c29584f1250610341b7835d00c21abc37d92c71d92197420146fb8ea638ac0b08e528d5f18643578e9f1c22058471b46af8d5e4a4c37d8e7d1da625fc47e46fb8df638cc0b08e0c8df701ac44d8e3711fa393a295c36b06ca0c3c295840f1c7a3a0476082f10df63a8c740836f0ec20d948a5827d1dda09745f146fb8ec21d7c3a987391de216cc38d816109e63862295c6af06d60d9418787610ebe3b147538e851c823b748dd85d70d6622e40b08e1d0d9a18b43a987391e1616cc279871a87df050c0318001081a07fc0fa85510aae0fbc35785210df610ac46e852b1d8a3a9c7428e411dba1d348dd85d7252514ae206840f1c7a3a0476091bb05e214043a685a1101a058429588451c321cbc27986e71de12376787840f1de91bee2a885570a42458494184cb09e21bec76c8e5502c238b237dc35d06d60b8c1b2830f0df639f471c8ec51c2a0bdc2808c1d023e2b5237dc6af0df638cc7428e0d1d2e0bd428082bf18391bee3a682f30df6394c7038e410baa0afc37388dd148d1bee3a691bb101a211437d850117b7058470e46fb85e61d7c0b08c87183a1cbc37d8e2a91cb09745ef48a1864632fa41ac6cd0c132f246058285197d10ae77d840f1dc1100e129824e80c3174c2ea92a91e3e018479c40638002018c1018eaf03fe3b341db820303ea3a340ff8ecd1c960bc41b2836f008a0004206836b061e496c13d8eaf1bee096c1ae83bf17b50fbe0008073081a4a221b4c7630c11050e0008063881a41ba000c2030002050c0318efe8287000410184030d6607fc76681f51d1a3abc0a18e4b23ee01ac30784f5148e232c47e875d04aa0bac5ee84f925323caa031c0010406100c35981ff1d9a07d47468eaf0286392c3b083691bee096c031875d03b222842fd82eb1bfa3cca1b4c20303ea07fc0008eaf08061acc7668e8d0286392c20588e482871d8c033908905e2))) (q (ReplayFast.packedGroup 6 0x3c8a098c10b0cc1041e070806324aa1754309810b1e3d03362eb8415045102a604986b3117203843018063040206cc14281070792014c2fc841f015204c40858433019a1cfc19c8141026e1b2431681770806186478587451e1d05de364836f06ca09f436d817704ba303a09bc76306de156c1b8855106ca153479c8f030806425413e8f370db6023c361825d0e8a302a098c7630ab60dc42a8854d1d563bec78f90950c363c8c78d87450d8618b2083c063050a024c35988b901c24aa40838131082a3b82098c6030c5e1ae402e8eab1df6239c0ec8f1b04c63c5a083c063050a024c35988b9101e49cc404916900ba038430187630ebe041c20684271d4e3b742ed81d900663b9c6dc8f0308b217cc1228698820f4aa408384150452132c3de4107a5523a8c76e8ef108063bb436191248127017407080630402024c206841508260a1409b81cd039e071c19c81071d463b7447e8130820f017408380a904ad041e75587c511fa041a12bc3c90c06017489882eb085209543b081b30e7e4b540a088fd02ee100c8a58f0b1e1e3c0c6dc8745046203ec51741778ec6156c1b885510a9a3d1478386db212a20d43a28f488283180c0d887630ab60dc42a8854d1d4e3aec759909508063af475b86db0dce1d1435d82f10c92279c8944137826e3a8c0858eaa826f1f1447e810702163b74098c4031dd9042e066872a820f3c6c77d88131be50336029836f06ba0fba054c5d30baa3ce478f8d911e15024e03187610ebe0bcc02e806301c204c405488fd0f8a180c89882eb08520954066810701263d1470083691e16235c24c8e52820f017403180e1026202a446092730bb622e447e87c5085209547768deb1b6a0254083927d1c7a01d41b492411db9041e776876301563bd2049c05d00c6038409880a9019a230493985db117645a446388bf255210a412b87c50c0644c41d081b106361d5c1e080331dce08a426984d1099a05040bb828f05160a1c04988b5054e1b9c37c86fd0cd6041c227879d026e1edc2454107851a11941a9887b07161fb40c1409380c6038409880a9019a23049398033117645a402e92a90452133426884d31dce0f043a785db244e10a412b88fd0f8a180c89881b1063616b42268107051a197c41c870b054a0bec93e816b0fb2024c085879c85f703842148063026202a412b831b0c06017489883a1118249cc01982a50782176c45d88fd0f8a06c417d813709321e743dc887f09421d7c686428d8fbe1e5c0b581370f39041e22688470c990336954805d11fa180c89882eb0852095431786310d72041c13083db006610a4147828d02821ebc8b480cd04510f6e3b08ef522963bb2083c0f11e8903363af87030dfe332419c8c5c8153180c02e913105d610a40d88ea3050a3aec05482611d7a0a4c2038ea68153175c01983c1117623048b492731dce08a4269808708b2132c708804f05ae04bc083879d019a02a46f1927f1b590a163b0875f05e504c607080630ec6156c3b083710aa215343af81b3079217e4098828507b6425475e826105e63aea1edc2851d4e101c75d82bf8bf21d843af82d909de1c8a142c41f0c06017489882eb1172230493982851d6e186c30c8ea71d7a49f471b82bf1bc60f6c75592d51b590a1642f8de3117247dc2fc83c90c06017489882eb085209543b1855b06e215442a681b311ae38dc93e813f1d7a261c84a8ea68263017447e81311e3604c4070841f08520954301805d2262018c30c843f0a3e176c791828503b2098430986619e2e110c6de46138bf21d8c3af82d9038e3ce46e684830d310a1607080630c06017489887c50262107c30c843f0852095428f8f2324fa176c17588b923ee232c27c872901e2184c0e3833917a20a14663461380c60804330815d0c26365a330cd9f0c27110c371451f8c061d843af87ad24e647dc46088cb01e21ae4319862f0e5217541798f4c887f107c30d8efa85e70b648c2413180ba23f407087c5083e10a412a8131118249cc2ed82f30c36186421f8def1e1e36e493e80950f26390221fc41f01c2180c02e88fd026222e446092730bb60bcc30c91f72262232c21992d51ba21ca466f42f3a5aa3722098c05d11fa107c02980e100c608040ec81310c321cfc79b413183b2017447e841f0bf21d8c3af82f30c3604c404786d302350bce20f86251b223cda0ecc6c911f104c620f842904aa189407886b90e9218ca070c063040200047578d831d1a0384098851f05e6107c2fd861b0c323bfc799889f1c9610fc40788a503b237da21fc05d087d0bce28f80e100c608040008d831d1a0174757876306de0d94772803305e609ec6fb86b701f217ec52442f380c608040008d830a3e0384746805d1d5e0bcc0ec880f24e6176c9668dc083b301740ec8f330c1a44c4175880485e7147c0708063040200046c18e8d00ba3abc72582f31b82176c3d686b303b24b0c79941d98ec61d8430c914b0d6e0bac0ec42f380c60804725851f02623a3430982f283b309540ec461384021d843af83370672452c8c284431e663cbc79387430ece0bdc64a451f8262038403182010002360c746805d1d5e0dbc1b2827d1e5623f440792730bb63704025851f1dca00cc0a080f91bee02548d380ed1c9600640af82f31c4a0ce4094451f9d1a01747578f2b11fa203c21fd2730bb6) (q (ReplayFast.packedGroup 6 0x18c0f98edd1dc23b043118163102238f202fc00500c606cc2fc802f00a63bea017c7630ec20f2c90f4027800a018c0008d7b0c4601fc98b8d7e80130dbc1b292370501001602f806303ee00040178d830c0235bc06d8d770bae208c0d987610ec600140008063005e07dc6c1805f0012359403280690b9e009c011807b1cca05646ae81e314de02a46c5406983ce07a430e8d8b14de05746ae40658c021d8c3b084f907fa01946ae80690b9e07a4402406980463992004c00500be018c000802f1ade07cc6b987630ec20d741b281b30faa364c31085cf077e0edc4d8400580c607dc000802f1b06036c6bb85d700be18046b781f31ae60f0c3b0835d06ca1d7c2d985f30bee07440e78d871b1e0ffc3648753117645a42698d6100120ff427c80051aca1f546c98741077e078c1db8efd01521b6c6604005a2d2134c6b0922701c204346c9812f0dce132c38483d72306197c00288b48013180403480090122359206dc001005e35fc029c06303e60d741b5843300a5017e03181f7000200bc6c181f306ba0dac206840f1aee35fc029c05f22c100be1f9806303e607dc000835d06d600bc029840d25764584789805f89de13c4171810a80a7018c0fb802f00be0fcc029810710ce1ed406d802d02863702083c02f00c607dc029841f0c423ccc3b18761079217e49098f2b03d2079c2fd898714de1f5427c8df702ba392a029c06303ee00bc75781f31d9a017c1f98ee50066036c3d687b123ee483c0298f2b14de37dc7898ecd0d5e0d741b281970b420efc0d540db80c607dc75781f31d9a0bd407c81631e2637dc9878e4a80a71d8c30e86b70d5a095413b86b91bee03e4964402f80c61d8c3b086010826036c1e485f9083e484c3108053005e46b4083874d11363d32083c7630ebe4a6c31986b9020e473c78d811b1e6d041e3b1875f1d66046c755402f80a6018c06d841f0c4207ac0f481e70ec61d842fc83c92426104c30088b923ee261c27c802f1d7a3adc3ea8a6f1c6e05746f1402f8826180445c91f7130e13e4460927300be04dc016802f028204cc0ac8107021a4b547104141828237443ea8d9e828305043ea92d51e4504de043816502c603ec07c8107026e050696a8e46826f172c0ac80ed021a3752083cd9b236e367a029c06301b6014c0f98e9f1d924b5439f8db108d63b3a06dc4130c02017c03181f301b6041c74f8ec11daa04dc0e681c7263e04c601988bb118245a49398ee7010e116407d80f91b6248dc6f3410781b6104c300805f00c61d5c098803302e2355c0b281631ca605043a68f4d0a36041a0b8c063026e0b7401984130c02017c3ab816502c6351c70388531c5a1d340a0d091118a22ec45c916923ee033477389870ad612e426d844b0b164a3a09bc7610ebe4612098c0db1de205940b18e191c7a13cc8c640e18ec21884186874081b7104c300805f00c607cc0708ec1235a22e48fb8987243a13e4760876302ca058c70c8e3d116e01ec086924b02b2218406d81e91bd61adc24d8eec81c3018c0f980e10826017c0fb8033019a3b9c26984cd080e22e44609273010e104c300805f23ee487422589870b1613e42b584cb0baa0f0c3ab810702621d4c0b1817110861e8c0a091330dce04da0a0c1411d5504de07d80f9026d05c60a08d50826f112c3e987bb10e2229c43f84650b32483432e86c90d3a19243cc89e513ba26dc25686dc82631d5c6a78ed9096e1f543f0816a820f1d8404940e1882618043b0885522d247dc45d898704c246b427c8ed90127188439b40638002018c07080931ad604c47408415020e3a141428e9702e222ec8b4813682e3175c13a4137812603840008d6b02623a0420a8063050a04dc74b41418b4214b2083c415050a3a5c0838e9b04c222ec8b48137819a132c09b41078ec2041a09bc4d31c1a0b5c09641318126018c73d80e104021d8c1b7855b06e20d742a883650a9a06cc1e485f9083e04c474290950c363a6c13e8e950d863a246c89233049e1cac16c83391d2e1b6c3a28608826300040498d6b1cf603842fc8e890866094c6c28da708d63a42054c7630d6d024e07080010126018c3018d6f015222e435987c51aba04dc17581311b2649f44028d64826f076c523825504ba35ec1b48d8a826304c4175830924be3592098c7610526452c6bd92bd1b1502a600080630126038405482850e9e363a054c093000202a46bb85f901c2180c3b1875f02624a6c3198d870d721a4423b8d7e8263024c00080a91aee018c6b780e10c061034098862d0baa0a146c741318d9235fc6c28d86815300040498d6f01c2180c2eb80a91b1e1d3c84886310c5a35ec20686c30806362a083c61f0a2e1cda054c28500c5024e031828501c2024c35988b90152104c031810702620764407927300ba176c30187630ebe4aa431786b9026e09846e681411e7104de07080930d6622e405484130c0618bc35c805d00c6041c09888e703b2203c93985db10ca232c27c813702e21cec30c833511d6110c6e441718ec61d7c0478dd10283091477741378ec61ab40b88f488263104c1428130820f0384054841301261acc45c8063057e041c098c4071d75041e03180e10126203c93986b3117202a420982bf10ca232c27c805d0bb607640838131083e0fcc070806304020cd40e386130e761d14312808f1556) (ReplayFast.packedGroup 6 0x11f63b1875f0bce1a421e5c0010796396c6d682331d6510ae2158f12804f009c78944758582366a227c61d086709dc35b43cb800210cc1e58e70886708b41158dc4823700041b7835d04920f7408d43cf80020dbc2ad835d0a9a1d7c2448828879708c46d141838242060a1e4c015049e092c04a919286a70d9c1ac82de8533005414c800685e300449304257994e1e2467c41718dd234d209bc88910e9005609b89e3002a113a09bc171026e00540d2417182e2005600a825682630e9c1e540db8666470200ec3a922b1005600e89e30262036c00e80150d0a4ab42b183cf071e48c416c8e0a81b7252400e89e30792095c95682f101b6248c2cc88a90f9e4d149bb82fb03560d4c43c896e81b7036c4f14257803a095c4f143cd870a39121e5c33325b90f2600e813113c5095e4fb878513dd0716119822b218d046e1b78432803b167400e4023a21a1b04889401d8b42046c0d1801d0046166c07581c52272272412b8f1b093637ca12bc3cb1df50716011801d01d6272408d83cb1be2071478c411b84ae278c71183cd079211d42558579023612243438f0082e305c44d8447786ba0dbc000824888eb095c4f180150046030423a89c3129202bc49144758b4236ec6de859d0b3644e2226c273059910fe1af8a5e84af04c47118257087e19744e18685129225f447789c8887f113c71182571386248c22680150046252406080af08ea25f41c7824d049e1b8c1b0843e88eb0f242268e2304ae270c7e48fd70cd227f48ad857f13b20f4c54289bc88e3435c868840f21a911ae86290bb081e42fa0edc38d03b51136226844f93621e244fb444d8b8e170435b81311c461b4c8ad857f0722158c22691808807161c201444d867216e212bce2304ae04c2222c0d3050e3f92221c5870b3110fe10083be8867000412544298242386a017c02f2575109e1c28bd4883f00041b7835d0495101e1c883be880702bc0d543ff8ad20bea1f7c37b0f850f6e2098f7287af39140908e56879f0e5c13a8685228616e21c5c39722d50dc61da84ce86d316644408e4486a726544b0885912590c163d288ad0b310c062088ffc85f71664440929c85f31fbc2cc42f5827e1f0a179c11f02d50bc62b4856512650b5e1d2912e857f0eec1b942a7888a1912149d17506e50a366ba83be850b15bc6474275872e1a143b84261872e447212bc47f0a89094e79d926509b508a609d8fe683d715fc0f3c68522b50786342892683b70ccc8ff41d9854a0c84394883683a30aa419983a7061d073e906887d0fc506c606a80fe8357048495b41778266057c0d080cb01fd05c64fb877d13f904de2bd875f079a0f3c0bd813682bb430483b82331f61050e1d49204828308b490c41378b26157a098c9f70ef627f205ac03f0169046e2bc93508217105470441078726071c6df913a81c70aa41c9931881c302bc82240db8b0e2722066c8cf01c502a63f3888909b1024626a83de810f0c04935407f8b6616f434a40698bbe47ca032c57b1891018e3a786c708e1017e30e86b680b71d8431083070e71015e008800d060a0562029c7490e863cba017c52b1af6103c6bb40279afe104c77d400983620be2002c1b10dce0bdc2d892ab03c100060318009081a4a1c004800500c607dc0008d7b1dfe105477d80531db90026002806303e607dc0138065005e3b1477f8069001217dc0e881cf1e1601fc0548633117645a406684d3099648fc70e400980b6019403181f7000a00bc77f85d71d4e07cc76280270066017c04880db01c20734083810b1e0e1cf445d88c122d249cc773808702c6116402b80591c82002491c8dee82171d8c3b092131d4e3b141ae8365077e0edc48741079e061d8c2ad87610a9a36e424784e90462117478389692425038604880db005e0014781806500c607dc77f85d71d4e1d8c3b081b303aa459c025861d1b7213a478340db80d2018c002802f03ee3bfc0f98ec500ca009c000836f06ba2574127807f0c6622ec8b480cd02c6132c0b28e41256a3872048c06303ee00140178eff03e63b140138065006600043b1875f012222ec8b480cd1dce058c265845902ca390434c8e1d12ba072491f409180d200140178efb00c63a9c0fb8eff03e63b14032875f0c661cf403f8f07038e1b4c74e4069800a00bc0318ea703ee3bfc3b186b90d863c74783405b800a00bc77d80631d4e07dc77f80270ec61d7c07d8db900b61ae43648f030be611f4348405b805e00140318ea7004e03ec6dc81f71dfe07cc762806500021d843af805b00d2257403f8633117645a406681630996390439192b51e16135470e407f8ec21d7c3a991851e1501a60178005004e3a9c07d8db9009603e49278dee80b700bc002802700c63a9c07d8db9009603e46f7806503ee3bfc2eb81f31d8a00cc2fb81cb1e1648dc3a9845908ea18ca017c1b300c600bc0e785f70be6188c032802703e607dc02d8eaf1d3e3aec7598eab00d2204405440698ec61ae435d86ad1d6d016e0d98063005e073c0e881cb0bee17cc03f862300ca009c0f9876325fa024406d806900b5036e03181f703e6009c311807f25fa1abc766405b80fe036c71c805b02621cf43968ed281b702a40b18e5281531d4c31988bb22d203342698163099604b470340919d92058c72340698d721b2436186ad1e6d019602f8027000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc00983970e7e0922009c73d0026037c41c40138e7a08942e185bb036a004c01285cd0366078401a82070416191420681a90e3a00820d4c1b5036600d4103879d037100d63ce81a9006a06e619c853a806b16ec2e6871d03c21d3420681a90e7a0894009802500430084060879d025211642bc853b071e0eec8fa81b90906155c27b803483c308cc0f041a98b8616ec0da81b3054e082200dc73d00360f2c4fc401b803606a448a8835123514ee486801b03c100d62dd85cd0e3a004c0128129036614ec3dc9013006a40a2119c1b703664bfc1194843872a1c8241fc0b31ab2216241cc79d1359072e0e58926901b16043bb480b8dc2193c37147d5841e011410447c1855e4caa3dfc069045a1efa3d7c61123391eb63a08f59204a23d420a902c8f3f17a42f3876e8f2f00440068158838b07147d9423d800208f20a2c3a30289060e2b78182850b0494142409182f6370a01ec03d01210a2614487c08ea71b448ae45c7871e460206dc3a701b50bb61b082ec855711cc15545c18cf626320e9c1d30b810bf61d682fc88eb179c7524445864e3ad21b7c3271a850b2e00082ca85db0dbc2e3425185621bd20d4c397035108a63af8eac83c31d4c4d641b98f5e08ca0d4c68523e903a61cb81e08037202c3af8445072e006c8a487af0351006e2228397101606cc01082510f3e0eec1d483a71c6220343d680e9044e028c17681b908ea006c14787d512ad006e012801b02a6324c4aa87970452266223ac3a9132109462228397101606dc0d984750d0a1cfc128447588ea089a074c01b004206740744837850e035c90047978f2e255241ac78513d511d623a89ac9053162447d4823870211e2408c2db0675202e39f880d101626b2407c3951305202e40592a1088920360db81b307220924119479f82f61d7c3cf480b93d61e1c4f947d58c62034c41f47b786f615cc0c241b9837206cc1c982de8f6b0ebc74c4727866a1c9a3d8c13f20a51e764fc877d13e505160a28e5e8e7b111448f47398b022272132c26504be426223ac78b13d5111622284750e721cf44bc89a906f2046418d896b10961f3c4a28799815a060239ec7b10f321d7c39e8395229206e40d982e70e321ce411981a50762240c0098021017e25144ea8979015a3b0a3ccc9f9088a0c6c23a87390f3225d44d3896b10961f3c4b9893c8f331df439c474d8b8616ec0da8013003606cc046864504151cf623a844504660cea23ac4750e7308cc4d6453b8e9a1e744cb4475888a0cd429d8013004a00844bc89a1017e251409480ad08e914ee148897888eb047c7c7444592b61edc5e3423384660ce44ad82330f6e14ea119c233075611141d4894f129611d44a883a7004a006c0a98739050e240239cc3ab074e254c18f81b50776425c2e1904b216e0bdc96990b8888b08cc1d48979074e26a41d5801b004a054c09d8991003600840748445123d11d623a823313e61bdc1aa87730afe268438189d488eb27e44f9870113410f2e4ef877b13e508ce4bc87390466004c0108799017e0f2c32e873d123e26840d98945015a23cc23a8da28e7b1d7c4cf891d128202b408f8d9a8e7308cc1ae8e048a770ce45e34233802606dc00d81b9004208cc1c883730006001c32e8775018d08ce11981b7003606e41de853a84671f54119838d0b76173438e89750e7a0e344af87990e720cb4811423384661f5229dc3730a76001a119c38d0f6a14ec2dd85cd03661c743f78233101a08b44058fa4901b19740d9880b1de508ce0d98233046241d4405c7670ea227c23f7c7ef046608c483d47ef9f5608b47db47d5836e06e43d883728f731ee44f8899f0e0627423dcc7b9132e1bfc4ce47bda0fe42d41158fc08f731c0438389ce8f6b000c8a487b50f6e0ef45e347b78026006c94f47b5877a256a3d8c0130036008405f80068f5f06dc0dc838f23ea47b41b947ad8d1e0e5c8fa479f87560e448a440df871e004c0db81b30042037c8fa479d823e24d23a9c75313f11e66009802502511e5e48b80d313151e4e06a81008eaf1bdc16347538f0227aa3a6c121024624aa3a0cf5920561044812473f8026008405f847f1e590ee614b83b88e7b25d44af870112ed1ce64af811f12491cbe1aa830e8e5b0a946a4472783c64702391cec7245a3d5407d8f8a8e2f02c40578ab88e1729d45148a2d0cc628c2384c7091ebe41440b2900c8e131c247ac8163203d1c260b0815f1edd1bf614085b904f51bee00b800d01811be65048e0e8dbb1d642b687ba8d9311842a184d8839f073c23c46bb8b160fd425246af8bd245ca330c08502dd197e38184da8c9b375c00891f08c6316246b14625815a3a849a34607a67a181c2e44623865e1f0a0c9ceb1032518861ca87728c27446c46142538ade04941294609827a3972303c8890fe5090e018805d1ace44c211ec23d04860dca2fcc0792331061e327861b099903f607e9123030d0aae328809908ad005600a82aa8bef00548d545db802a3b6a2e9c0151705173e00a8b6e8b8f005459f45c1802a181a2dcc01512cd16c600a931c8b5b0054488455b802a21222a8c01526ad153600a934c8a8b00549b1452b802a1c5a28fc015244513a600a921289a700548ef44d1802a475a266c0150b9d00a600a8028851b0e3414644b7832e379224cc04707d5122e00a895b1be9) (ReplayFast.packedGroup 6 0x20fe05886670471044e3778113099119e634586790051152e2a58b7305162e6241cc6fb24491f862af86f309911e663cc80b1015e2aba3cccba9015a2bca2edc77f044d135e08f83810f310d2e0e3828c836306c469742678ec247120d8c1b10efa34b2070c34b25f5001607080048017038400541b189ae2a2465c8b0d071220fc2ed81a3095606c41338b63178625cc3f187e7225a20b4696883903b6340c62887e11442047c196932684cf1a1c54241b18bb6135c133883f0956068c5448b0d0cae2d8c5e18973015a1fa43e68cd31a0602140d847e18e02314239ec1e30cde151c8e4820e8c5718ac0aa4657871e1a1c2e382190dc608041254267907e135c2ed81a315122c341c481730eb2195c5b18bc3180a25cc1d280d3042a0a1c3f1860b225a0a8c3f083a7066e099a32bc4ab03460e3c34386df0dc618445b186b70cae214c127873d0fe1217e0998857866e310c1ab866e90a730144618d02908f04ec644483f99de135c5868a891c2e1f8c3f4887703462d8c41f912d156220e241fcd03131e2f0a41ccc891dae340a3f0cc89180a0e8c4c247d18b1e03540e7474d8ada1c1c7ae473f87620682318c0850209176e69587791a5909ae145839d042a09ac33645bd867225722a5c29117d5135e69484679a5e1dec69642f985f218c220bc13b19090f1e098923501b50f1615385da8783163c1e043c38cd220fa1e0c69f01ba230c8c7920c869700442644305872e11fc1f48a9d0bea1dc20bbc5f507d1038607081770d3a251c2b48305138d05de0bb89f5128e03843a6834b255a152c2b483c1078e0f0c4e083c50ac6456c37b857f13ae1f4439f84d71c3e268c4458627036621ac20b863713750f164a380e10ad20f041e2865d0d0a119a2a5c54b02ef05dc070454b8b7a17141a5874d255a06dc2b1915b0dee152c2bf865b043a1f464a380e10ad20f041e389c113ae25ec26b926510b10d2e1a589fa8c7b18f437147b98cfa158a3cec57f01be1dba3a6c0e1135e1e244fa446792f602cc42c84670fd11cfe4a383c704a51cb62618b748dbb0a9419091a089bf16540dc81a0893b3dcc7fc80f9217511860f48028869703843bd89f4860b161c1e183c5060a12720bbc9ed0f0a27d2070c0e113c104de091817681c303844d7813706960f1c1e189db1376068c4ac89210b1a04f428188471129106608f8740826f248429186dd0e5a04dc4df841910d2221c26f8930826f1cb42918137083221a4439893707820f14057857308c104de09b874d1116137c4a1873f127d1d36423872d8dba148c1a589b3136a04dc39689b8826f15ac3a683c1078e0f143e380650cba1bdc09b472d8e5a24ba36ec52313ae1b7439686dd09be222c435834b0f3a10644dc479d911a1fb4445886b0dba0d2c23f83cd0832258a26fc56f09bd1b76070834b127e24bc20c8869110e1cfc36e89428e7f0f041e3873e8e9b03844d7466181a6302226ec0010415117e229802882ef1c0c26e40e181c20d2c4dd40e181c2214c48c80e102ee27d4197841910da1f8433087870efa24ec4f4811f107103860bb80e1138216844fa845f0efa27ea22fc5230aee0d2c1e083c325421a0c3b784ef05de438c910919882ef215c2c989f501c20d2c3ce874d0af2117c25587b91b321a0c1aa83950ede4d2c1e1832f010a106443687d10fc237ec0b7817701460bbc9599283232e3dda3dcc77d0f71117e4fa878708bd215e95f895890a71e1c4fa48498f46140a3a6c9bf0e9a24c2423c86b0831211692e91990b6600341f640e1928e0384490483990f2266a20cc3c10786021420c445f88be24ea41ac3e9153a17d43b7479d8f3a23fa22fc74d139904de22f813709ad1eee1bd83290fca22623dcc9430e9a274a1a5c5290696251a129c70304a50d2e1a589d70e9b0f041e3874c8f3b0f041e389130e9b15bc09080a91c991cf63e78d4088cf21dc233472d8aea0f041e3812101521a8a2e6d2651c89137e1e083c70e990d2e4d7834b034625621cfc88f110903861e083c51b1215cc070434b8a52149c39e88870e5a163426f88970ff20e7c1a586dd0b991d3609084d88dbb0f044d780650dee3a0c4a345cd8a52275a1a5c5270a521cf4443872d0b1a0d2c2e689d30aea24da2e6c175078e0f1436e856f12850d2e2c684df112e1fe40ba85cd06961722396c72d13951cfe37f856d09ad1cb6396856f12711cf6293873d0b1e16344e2473d9122137c4ed472d87820f1c26c81211271137e1e383c3027a140a26ec4dd0a6e137a121c2f7048517de4c085f70f061e2469f45f7930217dc664470d879606822fbc77b198d176e10c8357055e092c8a2804b0049174e44c8ddb0e5917361e283c70f75170e1d693328b7719dc01445b1863e0c8c61745ad80f223d22d2d2091bfd07168f481c48ab70124682812a8aa309dc04a8d5a8a9b1a1c8b2454599aa1dfc670453b8a76047c0918aec8a772b140908c348a570b0438681c2830f176431640138026061a1e4c013079105e6009817889a7004c51d44d1802617da266c0130bb50f2e00985d283a7004c0e942a7802616c2119c0130b590786009855a8373004c2a841b7802615320dac0130a8906ce009852a8353004c45140df8026134a01ac01309a100a600984cc804b004c014402180ce4b0a00dc5a50ee5004e00d873d036e)) (q (ReplayFast.packedGroup 6 0x1ae41df8937016e0ed411284af0dc21b7c31f82010c72081497986750d0a032448080290e461d8446d83dd0b06127426580f305fe1ffc9228085241e3dfc7aa825f0535087626783ab122a165c25980b7071e0efc71a821d17fa469c917812912a2253c1e790c9040a1b0486243cf92a20a4e7b5904d02be406212cc38f00f20ba428f85bf052508762678597071e38d462184b3016e087429289530f0a343c9238c12843b133c1d585950342053c0998597071e38d425983bf126e0964475808d001e011c0208921079e22ac10e845712b612f42bf855e84b3133c1d58597071e38d462184b30e46256c48891bf10fa0a847b58f5504b224fc6094911897a24dc3af891092b7165c2994951929e1e144a8494f962a33d44a78c5892b31e144abc77f1a7d255662d8a6b1631254e58a8d3b1a42324c36e8c5891ff16fc9a591750ee623fa4a8c28f182523fe5f682a0913b23fc5fc80d5164d02de05b84cf01de165c1c78e350756310c40283bf0b2a05ec6d089511e9645d440c86b70c36148425e826d113a2adc10982a092a30e3c62189468a8318fc01442fb99f61dec67c42a192a21dec62e8c991636305417d929d054a0e840b983810a820a824a8cd3f1632304c0b9875918b6325c58c929d054a0e0c1d082a0929f02bc08f8f94929340940af905490fb21f43c2877b010a336243ec08519ae1dfc66e40b790fa184405b86b7043a25224a5c41f071e28641df4949899e0e3c12585970402382a43ec4cf071e310c267838f0b2e382c43e80f111d61a140d384cf071e165c7058e350b2a0eac0d08133115746fc041831b02da1f6c3ee87cf115616642c38c47253a2c0243ec4cf0b2e0e3c70589371e96069c1c78595075624540d09175029e245c00081c910f9251e8a58619252d251610e8d44928702bc7e44941874e099a49fc77b0f0a30323b8d0c52176462485f46b58d6a01a21e2d16b0ee215fc9a542bd857a33920f6c1ed078a0a641b9493d875208641c782b522a224ee00e84231e09233e10c838f119d24e60a181e5017524de0018451126b19746af43c5856207bc1e2493399d6313c4118b0892631c0c5ad41ab8ad206aa497c5e71e8524b67fa80f71f7924ae2618436924b027499f49118afe236e2ca89110abe003c02582ab11b6115a491cff5216603e47b749218392374a48fcf41041d24760e383532275246e67d882318b924462ca89110abd1f06261891a885b10b4217908a8297052c3e0491b8e66094246ec20f11ba081a48ccacf188202bc0c18ace922f082c754918691d707fc475824c919f4594467824a9207245c0698902922f2d5c06b8b28922b007c0088da109bd244e10d84568a8b165c2a28cda8cf71d8433d841e922316540d0814f011a137c04c8722921f1bec169490d80da490a2c4c6e110161ada17cc58905f1242e3bf828f1829155e8d481bc849f093c2f9824884db155c1368372920703545fd4901898609b440c802891ff035c0698b5491f32f5c5ff8125157922c62cb85f68f530e0c1c08ae8858b0b147ae478b854a047c79a4403956e31046238c4f08062b3a1b4c56906d10b0e091859905861ea4458478391f21e2c3c18d3c91df23bc3c4878b1a7523ee2c381aa91f3330c3bf8cc891df330c3c28cc691d7010491848e7873a2fea472c12119d522761cb854909861dcc44e916a91bb17b432248d7994a02bc57348cf809648ba452ca4f114922b60238f64914b22b4541481d82fa207205dc8a501760092465c26f1416047c52548c7865e294a462cfdb1f0603d480448bf85664caa45bc6551b5116c645f85b1116e3182445c88b16b122fe2d888be9183071c89548bf865e0ca461048b98646325245bc32d182d22d645a8c2f198a1c1c65848b5a4ae30c437f8c28915b2a443838a4c8b630c9c2d8468d85520c6233dc68d0cf600a2452c8a500490f6e26186e90a41042e9a1810b07b6438a386c3b10e19229628f908091474a1c40991588deb130c37a489f803e1314805489d8d161c8244dc6852289225e10c8248912b0a9c20f488b8e0e1bfc597488595261dec54a488196d61dec5b6487d8a3e0dca43aca950efe2a3a435c54b03620e4462188650b2e06c42a581e70afe0e445868e351a5a345c64486dd18a1021e0438267046609f21ddc3bb067245f2097c019001a04ba432cd2d0f0a34aa3d6c2330dbd152e0d888650af621ac43a86830ede12ac9508a890f5a152c37186df0f3e08cc321870f0a5d1eb60d8886510d621d42bd84ab25421a0c3b78d99072a0dd45448cb90f5a14a444547ad8a5e13cc27782ef24420b4c5868c5119a6047c3d64875836221944358a8910ea4a8443e92a10f3215ec6518b9915c632a41c2857310b21fa43f38877105a4c9432e822d0ede45ac37b83951856047c164832d196d21d64328a89036221ac95080c511022a240d892a10f3215ec43a852919de221432e916b06ea0e54445cbc3161a34b4628832b1a2d22165868d031b1215cc382487599de1e645868d890fd21f3443a48818f32328c5cc8ae310b21fa43e68631193612b47d9487f9fb23f2426a8f9490fb0a445e148758c62334a435c86b1a55192e194811f1b650cae195864b23421f3c1a3890a90db02b46d2486b99721e1c6964867a3d639da432cd2919721e246964861855e0c62429c12302d5) (q (ReplayFast.packedGroup 6 0x19748ad85630afe1bdc54382f98242238a12cc01d17a20074519839105f22c941d58ab9093a310c5c983bf06722e2444c86dd07fe1fa45de853f10ee15fc8884235846a2bf411a8a7b003a2ec441b8ce2846b00742cb823510ea11f412c86311636176c58a4631842a109c1be82a18cd234f212ccbd30bb62f3211ac4cf0cf60074442919111020a1c10a86910a9a02c41c288590fd21f3440b8631020a08d412c808303760a8419c8f248d232fd406588e90a9919ee00e88851052464232cc13b064e064a32bcb150f0a2c6231bcc930f0a325a312cc590f0a316a292c65d0a49174e42c80b31d4117062c383fe8b07160c5e58785179d160e3bf877b1791018603089571a75159e62d877b18b9153658c877b163515161c8875f0b2a0eac0bd84bd10f215fc8b587730abe19c422b809d013e2fd48be45258dee158a132c0b11211096e12d82651fe609747f8447b88f6115a28fc6630cce2c8a26ec6370dc112d619682f2893b1c5c50980b3146511f6143828f179911ee32c837284b74324855825b200909b6481826c88db0a5441f400580ce0012234c3810f1511061c9931a88571e0c8ec437786ee1ea2202c3971135100600e886a87c708642a343cf875a1c9a01ec5e100790f1619c869a800b1834002437d870a18920d9c39503661dca11dc59904760d3605882871cc10b0e0908c28856b2f343318bd28537485c5f7415b86fa1ea40ad40e9808e082a029c2092512083a00ec01d08fe0a6a00ec4cf00a600741c783a9077e0ad407488cf0d0a2212074c14303e603a444242b5803a016a0f6c21903d9098e00189352519014e267805304c607ac14dc01d110909b65208a1f01ba2a02131c263099e165c71d4263803a165c2678053071e221434283c504ea077c29986b71549046e08d8a4084bf28fc06e8a7c8487011c1f8411b9502230c50f4053803a133c1c7859702362ff46d080ef02f616541d583bf1c7604a407880530b2e21d44658a8f08fe12cc81886c52031046e2cb81a70b2e133c1c78e0b1c7600740bd85950756245408d8053897a21d423f8052823703c42cb812d119621d423f84b3203240c47f186c504be28f202dca8f0f0a2a4a029c38f18861d7c2bf855f22b61dcc3288913077500be3068242803b007426780530b8e0ea410c838f0b2e1814017854d080a016c33d81a70cae0f2c2ca846d08f62072017c597034e133c1c780530b8e0ce462182190752165c412826d003a18142ca802f01ca065c46786850cea0a9c22b876106e6157c1a685830a421494451402f8b2a0e3c2e38339188608641d4826d0c0a165c234814303f207cc0fd81e5112e03a449388d3054e1d842af85830a4a1b4c10c93650d62042c12c401d805e133c02985c704320e3c2cb91551886101419c882500b6069c1c78219075209b423f85c7063616540cb83cb1a36007429088a30802149433d8029235e0dcc2e0894505460b0a00ed14b1ce6007202dc38f043210148aa83a908d2050c49c861d03e6346c4a28028805f165c25984cf00a624dc2e3838f056a00bc08d80e500b6354c0ff889682370ea410c838f2336046c77183730452000420f847d0d22225c2f88f148237171c19c838f188624f202dc4cf071e014c10c8c430b8e0ce415a8805005e24dc1d4826d119e046c1a68373047a11f402d820a823716542e38339071e310c290852504c600740f9889701460a6c55b82fe805f133c1c78053075208640178e3f12420232017c053099e0ad41d488a3071e310c2e38339126e08641e7919b127a0dcc114841f023600ba1e7c4cf071e014c10c85971886171c15a88050752228c49b859526aa233c358834d06e608a4017c47d005e15121a6c339071e1bc48a78d19112e07cc8a5801c856b0e3c2e38469028618740f989450d590a6e3c2895284b34cb466f40bb8d3e34ea030c7850ef634f2029c05300c202ec05ec687057102ee02984cf08fe01842cb838f1c6a1494621895912a501868e884cf071e310c029859702f616541d583bf1c6a0a6c0308687083e1b6c36f863f0c720804480913704990186267859700a60a6c1c78e3507560efc48a859502f6310c23f84b50a8a02ec4028bfd10fa02f49aa914f04b20dcc08d806108550966109851f054201b42b385691efe3dac3628b12817b01e494382e90c2a096404684dc8177014c23f84cf071e310c2cb8e35096a256c26583ab077e24542ca82250342053c05d8405017a07241f382130e460324102851905421dc42b3856912162c4a14dc38f1c6a0eac48a859502f6310c07889471e961a1c15a841f18a620641b986b70436186c0dc9354843b022c1f18446816f33e469f8e171631014e2cb81a7099e165c1c78e351886014c10e83ab077e0c6c05b8bfd245e0a6c3218e1f237e0a84109834d0586092214dc4cf043a014c1d58597071e38d45fe922f18860efc05b84af05361b848df8201191a0a82161c1bb12aa1dec62e8a6b16350a6e0f5853280a7133c10e838f126e02dc2cb8e350536190c3708e1f0882190c1d585950342053c0a4813317ea0e3c1df8525237e0a841a683490682084c2cb85830d360c6c1c78403058606ec1058249230e028c47f82ff0ef6014c58d85d319310bfe6878b1911f63492161ca6b16022c242c382c28537133c2cb838f1c6a0eac2ca81a117ea) (ReplayFast.packedGroup 6 0x1904014419b82f6066a435d28700a5219610f908090a719fc371483fa5b61a8a41bcb570d3e2d9a318c91f0dc115a635b86110dc50dc60498dfe80b70dc402d863086e3016c1b8801d255a15a21b8c05b06e22fba419ce8f040d20a605780ad16f9016e02d862500b60dc42b3881d1865209637f8ac8903b4ab400e47d584121f548b140b7816e391231ec4a90c791ea63948a5c80b7016c3d4838d003a15346cc86568f5322c41bec39506f91dd63948c7688fb1a7c656437d8f52007212cc7291931016e1be801d04b222141ca8d9900b5096641b847d072a11fc6cc825888fb20dc2cb85f71c7646421bec01d0ef60e5423f87751b32197402d825908fa0df23bdcd110ef6343a40ccbc30e522e4a3ecccef0e5231ca05dc0bb1a1d1e263c48c5a8f57010492747a99b3223ba1bec21506f9117e0da83e585de470c1f2845e8f0b0d5c8bd472f80fa0552392c30304191c1630c80288dfb1e5c39246f1801a04a2245c0290916462a356c1210ade3772345c57f0ede1b7c38a870f0465100620091968cf70d5c39745d3870a174a1bfc813233e1b82142c11f02d60dfc12b4125824a1c0c93a828486ff0dfc3ec42f982760be22edc7d90a6e41ca2ccc3ad0d59094e25c825285fb162c99b408784c608641d4838f010e250441c842305fa1aac44a45878d021b8a2c2c6ff0ed512b62568a848acb454c92d452d8e2206da201c40324b914ae54e88270dc5101610c838f0ebe079c342840504ea46042a788cf1a320bf41dd45158ae6199c059870510b1006e03287c70bde0e442bd875f075208642e382630452006c0d186f10df9119e53b833a88870e5c34585e90eed100e2fc84018c360ffe943827e84af095c44c42ff85fe22621bfc5370f550d162f1852a867f04fc09e8b3685f70bec563812315e10bee08f81211875093e0568238803b00741a240b7867e1f8a00ec0b7003a165c12782fa868b0d1405b8afd0b0a0ffc620436994ae02b45c64345816e007467742ff823e0cb450440b786e202da179c32905e50bd619182f4816f02dc17f88ee867f223c89942ff803a02dc19f856510ca096432b858505fd0cfe05b833f0aca10042c283450f0a166445487cf0aca165c71d837e868b10042c285650b32229c45487cf110e195c44c83450c4a21e4690433f816e018212bc11f1411093e43c852c816f007405b833f06d2161433d801d067e165c1c88e350b0a100c24e83910aca093c5678599114e22a44478873110e110c584857f1886456c56e865d04ad093e2c28565049d100e2b28bd105fe2c621b4c56519722f0c58680b310b22a243f487cf0bb621dc4548d170b3215fc29f910722b50cfe8c884670b0a15942a682ffa5622162130c359077d02de20080b704c215fc13a86f705fe2bac65a81210a290bfe2cb80b704c215fc13a86f71c7615942c2859911521f3c201893305fe246205bc565003a165c2fb81b1110a16142cc88a7115220cc3e7854d016e0da40ed833e8b070cd46ff4545866a4c42282c2951739136619991fc89670cf423c425788ca04fc12b445b827e04f450b4445948a0cb4532434582e612e4722818302420d12221c7031fc1100e528929d14250dfe58c889918b50b8e1b3835905c50cfe23c8e17067a0cfc2228c9886d3385c48d434589b20d1422d42ff8246145212bc7290a0908ee3948b42835704fc09e8b42803b00740d58256803b00740d58cf90f0a33d211ac87919cd00760d5801d176233e43bd8cfb23a2151457e8ceb070a0da42c38ce2835706ac47781ab003a08d412c8657093a21643f48877047619749a78d0b0f0a343a11dd15b0afe08ea11ac58310ea02c434b8597096615940628fd70a4a199c33488591a121f3c22141ab899e00748e88235076206ac24e87a90a8a0e441df83910aca0bfc11d8b0114262c242c38599115220ac621833915ba0dfc201423b8aca216411d87cf1a02110e45484428f53007424e85650a9a21643f487cf10ee22a42cc85650a7e161c23286691a2106ae8e8801d176a2ae424e858703562ef42a291908f170c7c429437f864e0dfc152812318791e0e0e68210844322dc11084568a8b1d7c2ca817b0afe15148ad8671113d1a5632886948eff0c8c56c45f58be217d42b14771871a0ce48c047278d563baa378d19b22e91b6e590866916c91b4e4ff80b314291ac650280b1154d137635584dc8443088413e46ad83c641f42a341ed800207b2348c72b041519ee2b2869110f219ec9588859174239345de46918aca19ec127d2b1049d19ee57587891631093e44c88591711021e10c8897251a093c0008086846b08d45fb8565046a133c2b4801d14822de455f80b1072221642ed87e90f9e300c43b88a90afe16648b5853f220d18c66098785181d15a6609877b182908d611a85650ad22bf22edc0af047704840d581830a7e14f43f487e710ee222411d45258cce423a11dc4650a4a136a11ac01d04762ec453d8235099e08541438afd268a0df43f387cf0cba2224454915b0ac616642bf86f70a7a33ac47284da85f30c9c3e14259979a1e145e8423b899e08d42ed82f904b22c042c3823a85f309641438215106e0df432e915b0ac615fc37b88590f9e22a42cc853d0fce222417c8d008bb7133c11a8259142602cc42c87e90fce1f3c43b88891152166429f853d08ca)))) (q (q (ReplayFast.packedGroup 6 0x104c7c147af8d3604b446588a520451e9e86890d508223dba3c4d02502c241523bbc8c714ca0c8c52c4689818a04b42d8833b202e3ebc276c8cb0e2e0bea0dcc4c30b2a06e401284ed0a4116ee34485ba81c70cd4071471d885e423223ec47d1985110e2bd84428db704f465c4665867e04ec5a5464b97ee1a7c6714623a2c23c24311447d88fa2fba311d30507d622cc4064621865a468a1cfc39f226518261bd864a8ab331640918b0286270cdc18945538af618822a7c8e9197114963c38cde8a3f1de468844938f0e304a248c37b0c450ee61cd83230771123e1d28608890f2f34228cbd10ef22f4a0c4c385031208e21f0c105224606021b6c88711610ad61a487a6854318dc3c4427d893a02b457e424b856a092c33388a684970a8467a417d955a199457d41258a3e2c7c3328b5080ef1b6c5a640759566149457b406382fe05f4248802500ee01e40368063170e4a3422883a906da09f4001865d0a9e05ec3b8915b034e01d438584ad024a18fc36a83ed129a124c5344125800619742d086e280eb4a34001865d0aba153c2d5848f0f5e1a42031c3a906da05fc0be8491004a01dc13e806d00f201d4001865d06b6154c2ac817b24421bec12591550376071c09481a70f8e253c19b8201128e018c29091512295018e001865d128e0c6c0bd81b1024a18648d2877700c6057c09e813f06c638a45a08701165504960d880030cba251c2ae854f02f6454438e87771252121c4a88063166a04f409f836307c22ce454d81251655254e09e813f1679254604287a91e41253e1ad9180928f12ac37140639ca2018c72447778cba153c1ad87771b02018c6c6429980ee03aa003c00705320db41ad80030cba2e8a4a2c2271115250618f82a50e0e433a48fc38f1b29246614782d68b2f2464197832d0b2d246648f83290b4e246249fc5eb0be21b8a49ec411214110f621e804725f51a361d687350d19007600e8a728f2300743c8478d803a1e3249cc01d17c124d600e8ad69267007460f4931803a31ba493c01d18f1248600e8b3a923f007465d491b803a2e0248cc01d18a9245600e8b8e922700745d94911803a2eaa485c01d161d241600e8af48f0300745064657803a31d2302c01d19e5139656c877919250f8e03e806f088d0f2e32b844683931b2c874404b80961814699890503920e3c946821922760f8c1ae88b703c606940cf80e5079613343c2814b09ca04b20e4cd33009618140e48f310499052e30c84ed02961cda3a0d025205a103c815460580964a3410c8d3307c6078c1d686050d5209041198267071e1e043a0490987f62baa3c0c8b71202065c0d6819f0f0a16742694741875a012c94682191a6609041198267071e069232bc52925cd09063408e7880970904025838f08331e041e4c7150cad0906699804b04820e4c1c783e3012a078c9178d53009a012410586d50c86204c1e48aeb1866106465043c987920fee58d877d16310f26312811f0e8207b666f877d19c1012e1f1809504320f240f6824b009603020f6c65d0d02000c0f643c99a660f8c0f18219012a1bec68c922f1aa60f240e483fb0bce082a482c2191b564512142c32d0509181e30486070e8e468a480c7610ec600a23f2c37b0fca393247fc68718a510260398408918323046b8913a8f7b1ef411682311f491bfe00e8d368c6f18dc59686ff166118de38089308a0b18dc2828cbe87ff0ba41ff48ab803a3352445c01d1515207635b8e6e8f13222c5b446258c4a31723c0cd3f0ef7331c3c08d3a8e2b1df43bc8cc28caf33243c38d3c8c6f0a5c1488bc88c4b1df462d45c1803a315a2cbc01d0b4e30b22c0cbb70cca198c5d345678efa34922a6c01d1e51089e00e8226899f02bc67c41ef85222f320f6c219075a099c1198219075a099c8ac81ef03da0a9c125405b8e0631fa00ec05b003a133c3c48c32899f016c267801d0c49133e40e805b0ace00762678597003a22aa030c11f02462c2200ec4cf0cae133c0308391003a16043b986f7253a1f9c4168469188618da267c54d099d12be5548b9483c315fc345876f095e1c54387864303c1153640e854d0b821dea471c8e3161923ee91082d28f531ea4549485380de0552358c3690d610bf63ac8d3e831b18fc429417387121d6409e81730972048472292af0fc644b444782fd031a22ba477c357249923ae38781b68587239416148e9998e1ca463248e5823e048c57048e396321ca456e43a197de0e8463240dd97de037465641258702049246dc3ad2661184e2c786128537484414d48b18ade389a455c8ef19791016956840487770ef41dd432b86f60caa44fc17d113d0d1601d8344838b07140644837906e2ca22fad2ad0bea0fa2358c6b115a51b2643988870d9122a6383870319ed229e3328cfa913702cc5124895956a2412442c49d14f52206817822d20310e761ce8abe8cb701fc7d4449585da196a168c65d000610da15ac2b5176106360c684950a05099613282d1163d21f686a88758a02437a1b4c0af06d11a360f7868c8f5b0e147509250850308cc140872705d919d621b86e28c7b219401241d38432230433a81d28a931524968437d839a371a02dc01d056e016c1be85971b6e1dc42fb442b895213740da863d0f590b860fa82e086fb0adc02d87710b2e0df4215408183ca0224040463b8c76) (ReplayFast.packedGroup 6 0x1ddc0e980c08283009c20684030a960ec40bd81491116164c255873b0f5206842e58797050202340a090090676074c05f9101219a20340fd814e8503009c1d881491116164c0d087970b96152c3d4873b09561034201807b04f6086405f9009219a053e88090ad1fb60fd41fb831c8293009c20683b102f6052419d81d30b4e03062c984ab0342172c3cb80bf01810526013840d076205242c984ab0342193449141498d72086a0a0c027111612ac39d87a921bd009e0a083b11d0e053c2068401128a068c25583010eee009c951808d05a6011c02282ef0d0614241a9827b03fa11c2013c4ab0af2068c39383b11d0e053c2068401029204cc2ca817b004e18fc14089010986157c22a802511fe1e9c85992e107ce458421b87bd140228bc513849114550c061d885951d0e2514255857903460504393814f081a10040a4817b0a7a16c40e9846b0e46009c31f82811202130c2af92e108aa0aac18080251efa073476592d31ed60edc0648f83045a1d2c5ce446b87623a1c4a281a3029e10342008141095614f42d892a3011a0b4c0e6804706a609ec0fe846a8a7b103449182d30a7724b4859414182820cec287c1a31289050618d83b11d0e053c2068401026605ec0e983390b4e12ac6db81410a46284c5cf87c3150d009e255810b004e143c33a414187623a1c0a7840d028214ec04641418762169c2bc8e8702f61c8c0a080bf08aa087c13d81fb004e4a520a0c1cd028114ee0208047040a11ae29d846b01ee3f347ea840f1f9114ee7fc8ffd081e40020a0c723009a042c0fd827f0ea60504180d24501f20c047fc41419efa3d547b580c91ee63ddc0a08f688a13148c3d74447927e4bea03ec07d2379042e223810b03d90f4e1e981ec8a0f142429e8506849f0cec10441ed83da093c6504469a2da04b2190c11f0c41093e127832115de11a45388ccf02420f3470d8ba508fe332a234c24f15de0c8467086a3199d0c86455857f115614ec03286f70fce22243f1912d15de0c8443c8ccf024215bc26d853d23c611a2190c3211871158e14784968a7714ec127c24f115514ee6678ce119be2bbc1c485c106422d2461c82f908d30e346218c6a86df071c95c432191560c84127c523049d0c8645582b7025a14ec190876519be1a6c38085a120650c86190876919c10c862b18c6b054a2bbc1c082b70fce20b44558cdf06421b741b7853b0bee33321b7ccdf0ac631ac45587e7105a1f74577811f08d20dbc37b80650a4633422b1cc6b0fce20b45778cdf0e0211a2292c0af191512060b5853d1cc61f6a0f6c1ed1156120453882910af62bbc2928cdb19be0cbc2b18c39072a45ac32e86571b6e332a32bc6bf0692174a2b1c291049e22ac1958523199d12065d283b50902158c455460b8d0e251a302c6050e861d3c81d4605a0721d24820436d824239fc722424f86da32840f68cd319be2bbc1b68ca10c0a0dec12787b70302332c23f8a71015a2e92127c60b18721814455857b06f60cbc3f487e70f9e205c416884b14e2195c1a48347224e1bdc3b787730cba0e5c5d28291049d195e455866d0f0e2e949508cda8c171814455857b06f60e5443c8773199e1bdc2b78ddd1c89181608f8121199e21e461c436d95de334c66f88ab06da30e408f8381065a17045a4813d234612d437c83470fb6338441585f78eae01922e0c1a311550db6455836d0aff068c5a4436d94e22bbc669813d0b1a22ac3b88bf313121fc43e7857f19c2019443c86f706da333a2bfc77117e60e9419c8973255e2e9408c834a8ac74a842928cda8ac3280c38b8ac68a9b20a4511426584ca1b4c50d44d98e2e2bc40568ba6873b0e743364405a0c241542079058835b158c8e681ac8757458493443698a460faa1a6d27b23750a061d8828085930e3426c42a39e7645343a6427580f246f2114cc5b1a4a1c1c69f422798b2221469c87071a39086e00e87650bed084e2d385c0803b00740d641eb8a9a1cec86f41e1813e0dca060d1f10e45007637f85a7044e0074060890b03ce158413a86f70b82069e5e284688183089c00e83911c160c6c0f3856103d609d437b92ad04c6101434281a711160ed44908931126624d449389390756208c057811f070233c43f487e705461f3443b882d04520b2410d81bb049a030432b802b1cc24c94034879110de200200ec90b044e4ab4062888b072200744988933122a0da44118573023e0e043f487e70f9a21dc4168657264a0d3432e89390ac6382c0f086f7063604b4164822d1f1d0076113888b255a007448d891110461c5c2b987e90fce21dc41684690dee158c32e93251225007644585c1070a089c956801d018a0e441da82a5063e047c0c087e90fce21dc41682c70dee1ee42b187730ac215fc0968f8f050e1e4447b88cd0c0a197499286a51f321a847ca41a78316069a0bac3a302ea182c109818e844f089c5474665866e19ba19fc665067e31b2494cb6d0ef22daa482cb170e062c1a442c7010e06347a3c0c7bd1de502c637a8d3102a90076058801d01661e02058c0b1015a241213ec22504fa2212472c64f09761ada463c75f0831229e4538a92895f1c5c25780ad15bd0b0e16188e51585156662c811f0ab10b7e19c82de890307b4650430784160844183848091670a5c1458c0e914f2a3c3c38a668a8318e42a0480da21a)) (q (ReplayFast.packedGroup 6 0x1d603a8ab90cce05f21bcc37b06f22ae22d1c12102462a622cbcb07023e165662681211599067e0cf8ab88aff43ec93b9062855b0ab45734561a3fa0d540fe91c082e715d40b94557810a05b22a9d0d721a2103c86a454d8c62248a2a4d1ed0b5514fe3748e768a7b0ea410c838f127514ce1aa92f885770aec8194531927e486a226c279089914b614a828f16ed1476877910108223e0a284c52d08e1138e10f8219017d135e26b829105162dc226bcb97050e2fa2269c227052e22d225ec4bd19250ff67f783fc8347068c07742f780420bdc97244c5801a4bea260c787194d12f63948d3a89670bc4910862a89572c6c26b8bd289530cdc64a444d8d521132252c61b24550e1e1c48387157112167f78484883b1ba4382437f87a610741bf886889431e7c8ab40058c92001207fc0af01aa03fc3e487cb225a1f3c249c4b31441124620790ec881b10343174489881a460a1fec40d07f91216206921c8837103431941ed883607b220ec41d03d9105620a81ec87ab0f540f64413882607b2208c41103d9103e20781ec890718a40f6427d893a09f21a6c603069911ee1ca862285370a6c8ea436f86720dba16fc38d05bd0e8638a877a83bb49b41d041b383ba06ca089c51d022510f62f5843c88e3154c2d343bb866e0eea162c3830589088604e822086570a44195446b9202134a226c9010b9d111667c877d19f510c6687877d1a2110165b5877d16d9100e00c86f08803129429f84a087ef047c09d82ff0a6a168a1fad16b10861dba1f8c54b22b606c21f3c219071e0ea41b943e588f6157a042c08503d90dfe2b586c8824b1aec0f64077824a01da0f5d0b303d63dba13ec27d17610d4e2a68560863b18442bd879f0b3614a432286d10ede1e74271935c86031114194832f14990bb644e825f84be2872094c01f02510b562498bee857314a494184f303da42343a0421b84362baa156c121196102ee05d8c12853b1e9c0f642318f0e1b6c5a2421b824232d2103c787163101860308ace83bb15ec2d341bd87ea07b20dcc2871bc1067e08f812116fd057649f83f081cf1ea4544403d80c2189200ec6b90a1e00742c9821a803b039c01e84830d0e00740f684a909ba0ec4910802722fe06843d5897081cf00f423984850cfe00740f6817b01cd00ce33f80330369039e2ca84a909ba00cc21540b989ba45fa033cf6d209e057c80e403d803a0ae40f6403392024382013c5cb0f2e02fa00ec3b102f6103401380e7003a25142bc84ab03460cec0e9803323321cec29782ad007a06d41f282d3249e013408591210a8100f6355863926bd00ce4a2801d0956068c1d8833b1b6e05ec0e98593004e039c20686b908b20954291837f00ce0814100863f0c7224040198e8b1082038401e80b882b705740ad8fa7045a3f420adc22b0462421a05cc0c91eee42fc7e6902b038a03ec05c829c807b05ec4a28593003a12ac0d183b100ce18e431f890108b2009c19d8db70a461034073837f0066038497d802b03a63a2c10081fb040a0adc35c8255019200f40e281bd0ff61ffc359920f09ea42647d680fb0539038649581b4807b3da47b58f5109ea08ac2ab8808806718e431f820103f6081419d82b7076205ec0e9825502b60384019819f1ee60324942909d0bc600f20cfc5e1082203247b4803f007b295427a4033840a038448082b7076205ec87185e1217e067c49e80330192070c3fd88030d66216c3c7803d21fa1134815419f8bc2240415b83b102f63d9c7b1803f03861fec40186b310b600f47ab82cd01360bb47bc872d11fa146c218415b9d7e1c6c37588050a41038687f90ed08223e02033c3b1081a009c073894509560dfc00e81a3067605ec0e9845904aa0384355827704e60b2c10587ab011a4c04023874105de03240da8a6d032e0b54202806721fe43b4207910a80cf08bc3fd88030d66216c01e909d00ce077427a860321c903864a284ab0dc1030644c811f1cad007600e802701960ec40bd8945034616c40e98db70eee030419783271716318c0708ad0818303043bf8ae6818302140608cc5173a0386056897322463e1a060c32311722e441488de0803b1ae4070801d0eca03040a4802701ce103404682d311fe011c177815b08e207f43a985a90435038601380e7081a03840add19f10d503862bc81490346164c0608083004e039c2068197011a4c0416988ff008e011417784890d061554859828101c21cec86f854f05222064072cbd10522331a070c5230a423afc172815b01c2039458c814187ae3492072c77d15d60f5c65a40e181c20a445e940e199660f5c57440c18292009c073840d032e067c0dc81a30af2038410390b301ca0a043af86831b6e1dbc34580c1157605042974281952a2a4c3be8a66840f039c206837e81c3103407040e581ce10347b781eb1d920304070c37f0f4d030607280e7081a0ec40bd804d25c23a2c01288a3098a130426380c10bd603820f5c0fb1f7906e60a481eb004e039c0a4819f0602103414080c10bd6065c072817b040e185c48088410a6612f41f392e1086e06e41f242078bd6169c1d882070e5646d44209159117e08ca140c0e705010c0620687a70503467c0a7d287041d052625589448283152429040c19ede35b486a4027804e03040d1840d0a610306013840d076205ec0a085970b62) (q (ReplayFast.packedGroup 6 0x6fc94182ba838300dc19881c108b24094456902e886310c4656434d8ece0e4c88086a9008e1e74982920307261e4494191150c02023c2e8804724b640248f8808d0e9e1b1c3cf906700e2437c1a690ac8f3b0e4c35480470f2213c481a925b0f3a1804804879f21be05848f890668f3f4a0c88a874f0baa07e486690ad0d9a47ea3cec39322011aa63c883930d5244023b3c3930ecd1e461c9910c8f1f1dac862477f88263d620ebc785067502ae0eb80ab03ae017c18a477b9a621f040a947738ace349a3b7c523254900d62bd80348ea715ec8b542859a1e340c5808285188d0fb649f83ec8e8b1ae485f86cb0d8a1b3487d90fd1cce43e2234c57b08d10d1637383448d871d1481646bf8ed61d4c36186be8ed742fc20790ba8923442c24890fe8ecf4404886840f21dd1d8e850840f21391d5e87390f9218a429c90c90008ea743ac36190ba8e9b089c2ac90328e8b40ac20790248e830c6c104472d820e0cea1a2c745068912560d8847f11f50af6014823309290aee15e82ba813302fc06280990de107be0f78787052a2e820f7c1ef0e4f2e6c0568ae482ff15e40bf914089271494438887b225a1fb424947158e460a02385c4d9112a1c0c1a94705a1963f6407d8f80812b02544a244d389a6251237fd16f128913d627a89448347068c4a2431d863a251237cc83112891bc68dc89448dbb4a9c4a2460b8c16251215cc2b912890da61b489448db7251c4a243cb87962512256c4ad1289006e00d894480cb01944a246d78f8e251236ad2a112891b4e92c89448d9345e44a245918b222512293c527128915de2bb89448b27164c4a244a7894e25122cec59d128915ee2bd89448af315e44a2459b8b3625121ffc61507fd1afe20790fc8d7743bc7c1841522191ad688686a9081e496c02390ee8d53104c7c146a78166281a352c7630ebe3be2342d05520b2103c83045298a522512291c52312891916002864482eb0e243ac831f054a05d479e45878c7e161a2b4c5690dbd19d647a800d227919b66e7816e886710cc3ea466b8dc2004c0854649810a041204ec92916cd025604e809522f119063a1874920d5177604285dc888b11146534635800a455a319c8f10ed518362c691328bdb3c3498045e98ef22a3a043c0870b8d179e44d8a0482eb05d43f145a194f228440598a3089eb01bc27a457f8daa1b5c87a44e78b1e04ec6fc91e2890b01ac242407980f2042a1ecc4e707b10f960f083e48aa31bec68c81548a5b0d6c1ac835504160b2c10744f5811a148c3cb44d38af249e2190c6350f890b5e04282d685ef198c673422d86423dfa01fc4f51ed100162f68393019200142f585e70bd218fc32085d1128a473417b81fd250e00fc2f0845d0ffe23243b384430d9608b45478d390cd62f2c3a88649125e248c2a890da88871a9485d42f7872600142f685e70bd218fc32085b3239a237420c8e2f090e23ec0e2403f819200fc2f086a705390a7e1aa90b084c70bc48f84213864631f20e5c52d18160a1c5e441c98a664602034c60d05ed00160028944805f1b1414f40058b4200140fd82050bda17ac2f3863f0c82032401f802f08ba01a43fd86b3088500be0e482050bd620ec01780b592923dca017c3f30392179c32085b3016a00bc2bf815f205d00be0fd883b016a07242f682050bd600fc06480050bd219042e88069045a200c42d808503960f7c265852f0a2e00bc26a8262805f4054806802f2069072e0e5888a816b07242f68205019200142f385e91efa3e047ac822d0582135405a81cb0425117633690e888871174320863f0bce17b410285eb007e032400281fb09ea021426941c983f6110c10285e70bd617b401f80c9000a18fc32081c91efa1ad422e41c9810a2a3c0e486cb0cd913d684e84112141134e3c783212492095427a90fb0d961efa190c32121d511767b98f771ed218cc27a82552491110e32085b3254a465c20fc9450a463c32002c5eb040a19041c990bb0bd2432c352883b209a174431f85e703f6431c2d987fd05d243347348004872716844a24005a132096c00290c884c7057c83241cb88b207ec10285ed0bce18fc32084b101921174112841f04c603cc3fd86b30886134c34286750c6649240e5804b071e0e4c19d46758b6a16cc33a46858b6a16cc7b58411217e19d69529197151a1442269c6410c7e081422e8443125e116425885b30aee1bec8cb86a50c8218fc22c84b10bd217ac10285b3125e1bec8cb85e10bda032411280f30ff61acc0fd85e70c6649240e583930a66229446784d28c6718cc7bb8f69257a3dfa319c41106421e3c850445d8bda116425883d30bce17a42d98675239a117422c84b10e161a1406286328d4b3dac20890be8d4302147bb468585d2465c06187228ceb431c7be866d254a0ba48cb85232006030c07c81c5145519b687d84111ef918ce7a884111f9918c63708275021512d68688f6f082a435a190c41121f90a1609e858d0642047c19684b5050a0d1c3ed87431e7d102e2058303062118be96d8e448c57104482c462990f23492311cb8510f22ee2301cb6b0bef1e1c5a245e38dee11c22f0d0ff1f02104487645cf882a3df22e5c905159907860f0855e8b8316fc2d9807f07e900fe0649285007e3dca2d5c2c3025a22d481144bd897a34aa2d3cd791f7905f6191832f1721) (ReplayFast.packedGroup 6 0x42c3d9820b0422102419b8f40867f11141c980370dc603a4456850f04c61a1419f8ab1066e1bd4621403787261114074850f0362108410181fd121e15940648145037a3f348508ffd006e42fa210c44503620e4c53d80e90ee9102653d850f01d21c8c29880c50aa22ac419f842081d303a420488f50b5a029c3c28a7a88131e6c370861b094a1024287820f03820cdc19f40e98f361ecc1f6867501d11e1637d87228f0340047fc840f1ff91dd61f481448e3f33e43bc8cfa8d830c9c450441d8bde1072345d0c50d82432229fc1ad0dfe14fa32bc57b1069172e0578e591c3512ae5e880ad163110c63bc8a94868f1f6467c42f98b961c7c4128aca82cf05ac1a38f46828b059c68184310cae311c0ed8c7709563404687850f028a2d5a0b3cd0f0862195c62381db18ee0c9c2558d010a4e2c04090850f15022d5c042813b05f2059c1c28d110daa2ed232bc4ab056e10c41c98d0f025a2c046808123065a407c19b8c7707ee143c5ab44ab8862148c28785291a1e2a045ab8d03010a04f432b8c47065a07640b68c770fb62ac462187cf16020e4479e84aa8caf10c4291850f16ae340c09e8d0f03b61dc439d877502ae03bc1368fec886332b432b8a81160210c468783930daa36dc3418bb5188e02b4148832b0c12340434588e68caf2a0468786570a52021421888790f0a2c046718c470ae6030232bc4311a1e1b543c88527195a338c5808bb51a060cbc14887810cae1e7632e86fe8f231b54062857b106a0e4c6718b010c2a34023c2c32f065a309a3c0cb011a02094c623477f866e02aa3b5c50f02ad0d867aa8ff908223ff2130c36104c116862d0876b0e2e02b457d476b8b421c5c5d747678e9200823aec4c3097e14ba397c4c30579093636a804b11820cea094c24d02510fee312811f07f505266568ba115d6330c28a8ca682531e040a440c7809204a406347298726419a1eeca630a520f7237ac8ef0dcf12ec2db87368d8f126c7fa4417973e0f5a1b1c363082e2d821e1cb051962348c5dc8ce707862ffa354cf970e9e3e6a0bec17d173a0c9c5c544af912a0cbc25746a784d6283c55e80d715fd09ae55c8a0f15ce09ac55e465595b22e440568a588c6715d43194135961a2c6c5848135159d0e6e1cd8e928ca315d42b88afc859b0b34096462d895e0c8c35844d18b8a037c470835709a118ae2578a7b0d4e289a246c579091918561e989428c2317848f08413a21643fc2098f80881b070c8d8840c8bd71ca43ec87a911c61dd42498b428bbf447c0fe867b0db917462a9875109211426085829d0ea21d2c00285e122e61472039c5090dfd00862ff862d24160082026c0730099173e2c981a08b871b34360876b09fa43220adc15b1ebd0b0624882c10d8502a625c8121030615bc054459783fa159413f45958b8619322bfcd9d0051134e4a98c8302762d7a262c10d009e0092258c3d321c511763cb91e482b7056c82c42bb85764372211c0851ebd108682a862b1ebd014e03980a70f36014a20fc595056e048c2cb43eba04a3d64208902a87d306f41b4c08507263dda124c0ef00c60ea4124821908461844002890107ce466c8a9922f0b8e08048ba891f22a109261c780ef0432092410085c686cf1b8c370880b127e187448084370d3109ee13d902c86630cc48a983ea8663454c91280eb260a134a13dc77f205509662378a9c83cf1cbc0ab82af104107067af9061082a41520bcd2ad03ce03120adc41320c105262d38bb0825f194434c40d98d361782061c2591a7d023e3c286dc809b4044370402f86761ccc2a0402d805e00b41c9845d011e4784026805103823f5c81780c301ea400c8a9819702be418a061c393005a1174017808f23c2014481791e100a2232c37f80d90185023e0e08085025e15dc1c981c10a460fc40de802d08ba13bc887802f108240bc0d6816521b2057c8318a7d14fe1d0c3be808f14c2143c97a412f805a0e4c87d40f9849a056c51940d986720a02061d1610bd61bfc172926f05be0a02017c393005a3df4884841321f500b61c9802f005a173c884402f805e0e4c0428f7c80d300a429186df00d21a6c37a835f06ce09ec2b44069838e25b435b402f8b3a00bc02e8393233e005c95280d91e2e144422b86550dbd00be02e919f0c2a0ba4943802d07a205241779121005e003400b82810ad2050c05f405d8c2a1912017c00d002e11fc05f402d805e01a40bc85df00ba030c94390af01b210943fe9069011e008440491a901f21644285852302be4b848b090371fba424c210802d0ba216cc0e19197056e04ba07cc42520d20cc4278815f206d030e262805d80d2177c87892f320ae0fa403490f1233e107c952402f80d2177c943836921e2427c30a919f05d23fec874805d09621ae42bf90bd01f2241c0178225076e030c8698fcb040208ac84143e982be409a1b4c84506d200348cb85b30a460fa20bccf271dd217ac0bc45df80d23dd47c284c58bd64a948cf800d0a464bea034c06903830e4c7be4069838201a41c9833109e240bc0af842520c501a627c85170a32023c1c9906302be4a1c81790a90e924c2403486e7221d0cc68cc925d0b6613120e0c39321d106fe0fe820320563f8c80a90190192183c3ae8809235207047ca81bf204a486411288fa837f081480f820301920f7481788810bbe))))) (q (q (q (ReplayFast.packedGroup 6 0xaa43a880f3024e190c00289010272052428e8841104e45848fc83ab01c62e841ad80e1038905260fe82030ac24a8c18a4139863620ec44941278636149c1a68519112503ce31c8d55223103762918cb50552149c6db807308f6329c31c873507a643ca011c3c9072611c438886ff0bde21e4154852708f6008c39a85bb0cf20522011ccc3079e03740f485b90c8a008a06ec7b5062a2d1428c851d096e03748044093865e0c9c632832d18661d4465c80931122221c0938879199203cc1404127996a22c45754093865e32e41938c65065a30cc3a8874b0eaa0c6c04983c9198611c43888879196a049c08e8aeb0266037c2c58cac824f17dc118860c823b0ebc1b88964812732e463282a9063604743378bef024e058c09e8b45075e259457585cf1bfe032c04981e914ce171437481b310c633240dc8ba0824f32e428380570c8641b483585290dd24a0465a80930bf644cc824858b0909047665c81330a0e015c2948cb5226614d4575821b14ce22c408e888d19921fb46db86d5268a386c5d8411d997204cc079850700ae14a465a8ded15d503ce44887cf15d6383c4b9811901c62e8206fc39f11610346327841c8043175c01040398726002e0858039023a042c01c82630d0a002c2a5813d0c062d9a005c0d1001600e4297810b04c62ac419b86852146154c0218161112a1b0c27985d081a300e4085864d0d0a06ac067c84716c500e6085800b121e033c02b8fcd04fa00e408540cf8a1e042c4878043019e33d454780af1629033e453804511ae133c10340458f0e476a021c27b1f99002e297810b0016033c28780d101e61a148f892a3032e010402286c30afa1be40648453083221e406f81e9024e042c02185c3218903ce06780d1075e164c287854b0216002c09981a100da496c16993010d862ff40f185830832229c23f812701e61d1473585010d69049e62c811f162903ce34586bf0a0a07bc7ea40d1819e14bc287810b0016034443c8418819f042c005852f04c61a14067854b02b6125427986c30aca05842a981f903fe0cdc064873b09a60d8c021834d0e924312067c10b04c61a14005813d013a042c13186850a5e069403282b902c2154c19b81aa80871b34219403987261b842c9852f00ae002c4878fcd02f60fb4265822f044a1b5401b80cf0056010c02286c3050202bc01c90e31df603247fe80f3116e065c40084eb0d0a1f5c1608139024d033e1c9890f1f9a496c067400b801606be30588fa823b0fb40d240d18b620cec2a940cf85023ff401cc0f7217d002e0a2839305de1a0c34380571f9a11641f6852f099608bc0d2828121c643e42eb803907be215442e86b30f420fc417591f12546472402286c301923ff40d781c301a2033c08e800a85d70ebc17583930d0a173c92f890d03c61d8a1f8c64d0e761a141a6813f0e9219521f6c393045e015c15f850f1016098c34283ed0c1623ec7e685650efe04f409f845b163a02b454d43ed845e0e4c28782630d0a015c487813d027e0e4c1f680371f9a0994558845b015e2a6a1f6c391188606aa117c057072606c4544835f121e1b543cc8fcc80af0e4c1f98057094a11d42a581b11512243c36a83910a1e1e64621873b02ae14bc7ce822f06c618e41a687491fa909ee7ea840f1f91015e02b852f0c7211d4117c57703620fc4475815a825f29ec0978a330cd200b20adc54b00ca06c202bc3f3072614bc08584f104f608bc7bd84a50f66057c108820b02b6015c1f6422f87e60e4c0858601045e1ecc252c47506bd08be1c9852f021613bc20985d509e209ec35c80c9045e46a445d912488eb06f40a244338eae08ac7ea4421836a1d7416884f68543229406a82a08813143c0ed926286bf152c95681b086973f7c7cf85011f9d0b1633586e2857f0e4c3704249872612d210cc3bd057d076628782a080b7016c14788a480b7229414a82f9066e07640c7870300b6143c5ad418f863612a46918bcf18220a9479d83a904321f8c287818f05410766383877918fa2ffc1d481750a1e2d6202dc3f700b5021e9128249244100de01b871f19e900de67c8cfb088a0e4c1a586e30dc2021c01b82c503e6084419c8337188231cc2878b5307ee07642938b0c83e70f2c2f981f31c2645dc91d42c58cba082c10781bb06360ce419b8c4118e61c04152865105890d2e3218036810f00dc321844514f624dc1c986e10dc6021c1a585ef24760d7c937871b0ec20f9c7a5435f8a5200da043c44507261b8c370850f0c320d7c291873b0dce021c2c4435f872633e4371865d19f62bf4675865107121a8c8a68584869733e422283930dc61b8401b8529069604b419c877103b60dbc23a923a8697111401b852907260d2c30280e905f50d2e2ad80c50c0a0dbc17d433f897610ca074c339123a0cfa01bc44501d200dc0e0c50f0ac900de0748393088a00dc291890f03820ce4130913b0bda0cfe1c683bf06be0a344768203247a1b820e0c90f14f604b417d814f9f2a3f8c07b901881d311141c980370a4603a419c82fb025a29ec0428f5881d303a431c8393088a00dc291852b14f602140a782e90a1233e20a7ca7b0e46156c0628f5906960bea074c393088a00dc291852b0dc2042c30d92770a2e143c0e0814f088a0cdc19c83c5025a0bec3028b4f027631c201bc445072603a401b86e1067e) (ReplayFast.packedGroup 6 0x15b438381230706250418f82a5006e33c41638663105e2a7c3ef813b0f1507260f181c885d72ac40ea42d98a7a171a167c1451a150ae643c8430846f0a5443641ed8c4e190c04281bd03d908d63148c5a842f331c58c83ef1a49072e16186a8819b132c1e98a9d07263f2203fc65f09b6178c62c405983061f9c44487e910ee15cc231846507a2150c16c40318cba00c467a8b11179221643f488770a4a341a018c8950d2e00c40428059175a2be414a838507c2047c0908235187d016634b803105720c6c04280c500fe2ae402c84cb0c460ca408f8b9d0b960e448c081ca80b32a745dc83930c2900c644a86970cba03142938529059e00c455c8bc1177215cc05484b903060f443f3888905b100c632e86970a4e14a41678895018a00c45858059160a15ac25c88950cba1194438887b10ee206c57f858b068611b41a783510fa501662258afe80630a5429485270ae60e1442c8427046e14542e985af227e1f8c3f487e700620d2410b8059225a21dc444846308ca0f442f2854305b2122468a88550b92033216cc12109b61bdc238812d072621fa167c895175a2be46768ce7052a0e14063856f0dee1eb42388065069230fc3048ca48573225404282b9175a2be414a838507ae0f84673811f10f230fa15cc08500fe2ae42b980c10c4604841bf86cd0b9501fe38b8459018a1ae43338295057201fc32d8fb5090619243e587cf10e6216423183d107a62c14291925d00710ae61c98fd6819f0ae406781ab05710b060d5835e85731cec0ab87288487090c0ae92e7001a245a0a0c69b0b5604b41fd86252042408c1bb82f90e9e0502110c6830dba08848f542919eb617e42e740b98726149c05c415d87260572143c5550e5d09ee7aa8f7709363dfa130c3930db108c65328a0f07de2a0a117ca13152a046c41f8a86826b40340b6841f0fb61f3c70b813482930524547408981160224012421b8b1a04f4090856f0c0e0cf406387c30e8e02da10ac3ad10c107be30783fc83870cd409641b9800600ca0cac2d908e100f601e82c2830f3e540af8f9c811f0cec390808e82ef051486a86c721b505962ec840c80430c847fc8feb004240220b0d3132362061a093c6c119220cbc62f40498092494c05f407980da01e2069cd211986393458a40a7a32a22ba048cd0b0f0e32b2005c5230a9602441e4857b118e034c0b08127062e1b740d681a500160e5c27080a682c3148c0b0871d0699058629187490e86442c277908d0071034e00982050c6a191402e8e690c2e426c86d887d2166097482886c50b2a303a048c8a7010a0f240098f6f012221e419d80d31ef639a4322861702c23dfc6998f691ed609744598bee81a7148c3a4874f1f06049c7c04091914e02141e4857b118e14bc04881611ef6034c3a48f83034a1434053853e82c339a47bf8f6b0d8a05265e68291198502461e488a7010a14bc0098f6f118e0e5c18286dd01a639a4322805d0c2e3dfc9a5803f1ed6069412e82cf0d8a024460740d39ef6042c3a485170d75029e2f8859302f6157c21b86948127081c0638d248047004c1918c968027024c3a8874b0636029c193832d0046034c1c891ff0025034e29180d318462b3c0968a510d36313c5588c4302422e241ab901b20820a1c28d866517b1034e28781db071a2d0c6408a5d15ba32648c083bf0ada1a8c0908be707321f8c3f380d3225a2224991819480270e4c291857b0a4e4ab4032817902ee004c5218c1b1582185460c40138dae19f4338806500e61c442a083930dc21864009834c814f029c0a48327192505260538779004604e6193832d19322974611850f0dae21e43b88b430cba2b746408be7024215bc1478139172611fc24b8c7282730854056818881e7076c52840a78046029c196877902720c6c1d3840681a30a245d840a7865e330c19680f28127024c053874b064e0cb406880f30ef21da409cc1db18b903ce0ed8c5881a3324c3bc8c89184632643b8850f10f22f9c5a1848f1901031e2e688b0814f008c053873b0eaa1d44063874b0636143c1d3832d03b60efc1c780d1036231745998acf14a22e2409e89730c861f8c02b888f0a0d034639d83a7077e0d5c13083930dc2186439e8588818f031c36b806501a2447c15f40c7863603cc197832d018e190c294813907261ba488b86e0827311c409682c32071031e02b873b0daa15ec1c9852f10f230945bd8127035a1b745618671100e02cc8818fd30a820f740638a38824f13bc940911f0c3e002a079c6830e72037e3748393222e447c36c40a78e96029c01186d507260c6c28792ad07220c9c1df80c5074e1dac06e8a8914ae179c22d8fa281bb1ac47ed40a78ea21d2c3aa80a7004606c4193850f01ba076c06f852e81bb037464040df8d36190c88c40dd96862b7409e858d01bd029e011874b0636029c1d383bf06ae23bc294839300ae208488040a7864e06c428787510e961d543b58b43027a41b4838852909e6015c807905f02ca029c7b04023865a0c9c19787510e961d5418d8c651866024c01180dd01e6049c29387350726148c15485170a3619bc0a48139082505261c991730b6a207209cc39309220df422341278726148c32186af0a2e146c093820303fa1692093c50923ba1842079c31b0eaa1d2c197832718ca0cb46198093004603741c985230b22)) (q (ReplayFast.packedGroup 6 0x2940d292ad010e1adc1b0877105420362052c59b0d6e00740a8907880830024028839300460bbc0038639006616740348455040a080c47d8041252238bc14f84df034900fe12f83608047166c02880070c720024019859d00d2114c34386830a821554016803f05020dfc4848085173e105c72280130fce1f740b481330a421ccc0118cc6807f001c368802d09960e4c287803f0bda081410181fd0382165c0bb828d037e096c00988f8807f143c0528051000e18e400480330b3a01a436884730d0e1a0c0a28455005a132c1c98443007e09ec0d180eb053216a478683c507d613542f0403f872600b4004822d000e10447e680fb146608ac064820103ee16a401f825d1481029602880070c720024019859d00d21b4423986870d060514016839321c642ec8758fc909363fe40528f7301f628cc140822b0a1e068c3b880c922a6458a052c00909960e4c2f681c106fe4092034c59b07261bc432e81b880a3166c2ce8033000e18e431f890100a201a432e80030abe130c15381b7018a00dc13e80cc80d3166c028859d0066002400386390c7e2404265839300d224dc042855f252a130c1a8803707a63dcc2f68205121e1e242d340698b3616740198009000e18e431f890109960e4c53d83d31dbe157c261828706a20a04287822e80a3166c2ce8033005a002400386390c7e240426583930aaa1574028831726ba22dc469889f08ae003c00b812b011a0fac391812104de01cc6d7812f142101460a2802d0012001c1c9875b267e2494155800f002e023411683610e46126c2588a7a8067132c297402d899614bc0168009000e18e42658393233e1e5497982e91e1a1bec3918a7b07a602d2016c009000e0e4c8cf802d05de0c1491086d50c720ba4943863f07261ff4034402d800e467c00680170c720ba43ca83930eb61a0c34383ff017e1c8c51982810a1e284c1c2862f0235002600384cb23c200348cf84cb0a5e166c00484cb000e209c8f091f9005e150401681a5032e236447f843d22c218e431f89010726038439181c5146500b600680110a1e0c9c20481550a361a6c3bd40098b36001c265882723f200bc2a091e111fe003421e91610c7218fc48083930012143c19385490a5e1d740708521066200b41b881a90e461dc451988a50fdd00262658007104e47e4004802f8726114c339848c8013166c265800723c201448b086390a8200bc00482e503521bac290852e8013132c0038827005e36dc8f0800d001e47e421e839303f6002407687148013132c003882723c223fc028802b23f210f48b0825505020e4c04280c907263d7c7a88f591eee3da47b58109001208ac0528ab8805f001c2a081a5099600cc0fd833b075e0ac418c802f0a5d00ce2cd81a50996001c8f080330b620ebc15881a10cde2ff2019c4cb000e478402891f9087a0e4c019826f203d00ce1c981ea800f132c00380330932011c98286da8067132c00385ed07261ae401986c3204a40b40f89287084a0f5481a90150ece4032019c007035e243c019825902470e4c13e8042806700cc00381af121e132c2f686d504821a6c93781c705be0dfa019c1af0242048c003890f099617b41c980330daa041c17d82f907a643b2019c4cb072606bc003890f0bda21fc1a9847101d200ca0d7c007035e1e5430d82be835f0e4c00381af05de1a0c0a284cb0bda1b0c1bf82bf0a1e15941c1869b09220a843c0438386721dc41c683bf1e9610fa1bfc121121101861c980e900c1096628982be8067168444a877d0c55001e15f837f0996001c12c82f6800f132c17b859b0a5e16748b08393260a2a7400680071d5200ca1bfc59b09960e4c085859d0a5e142c1bf855d250e0afc224881326ba0034546860b24420bbc3418723041e082c140833922c50dfe085837f1e263c44288437f86fe14446be84151dbd0dfe6bf84151dc10df634d874c86ef0e4c2a6404d840a01321b8c3930ad10d8e1c9863086b715ec2e042bb872616220ddc1bb05750d462bd83f483df0e4c295406b80d607ba048c145012105de1c98176869f0e4c22f434d8726161a0c6c39303190876253821c85eb0dec17a434387261372196c5bf09a10ca61c9893e864f08942fa431f8726202a18bc3930dbd0c162bc912085ef0e4c37142a5828a33f2151c57b0715089e37583d8803711fc00d42258dae0e4c032870f09de17bc33885410cd614a4370852309fa00e20ecc3a30cb1069e2028b44831f0e4c2d682750dc1059e1b48280826f325c3be8c9880eb0cb4310813d067a059a02dc2b7025a1a6c03a841f00b60be409b405b80b60adc03a841f0d3604b479d87e90f9a04dc38188a9044e076415b841f015e04b4330818f018a2f3c14a8f8e831f0adc6088225031e171a09bc3932065016e15b8075083e1a6c0968d2319d2347c583832d0ae6016c0d39023066e31fa02dc2b7083e04b409b82b7052a0a3c02d8bbb0b8e300209bc393203101d603a81370aea0a8c2c082a5006e198c0d38ab118f50a9615b870105ee089a151c57511321fa443b83830c6600dc380852519fd04de03a8b050ef22c0a03ac1370e0e048c15b869b025a01d481e8ab10d2d01d61518137156201d2151c137054600dc3348ab1090d04de38383830a1e0a9427286a30546031c3f38037036222243318c91026e0b1e29383d2854b) (q (ReplayFast.packedGroup 6 0x82c107872b05960ce402640d98b36001c2568683031a02f432e80030c860c7c15f839306ce131c27440cd800e14a4256843b0c86008c15f831f019a3aa435b40cd8b36000416880a59e96132204bc59b00d2001c321821d031a02f4256865d00060afc2ce8529068610ac480806f0abe131c38680970876298c052820b0e5602d63b881a4814b09dc0f2863c812f166c0038643043a10ac0c68343120212b432e80030b3a01a4037855f098e1c3437991eb00460d7c05e852907261b240858f15010602242cc8097034a481c1d48771019e0dcc0ea81ab11c60dd4064900d20b641741b6834480df166c003842b095a1a0c05e8643057e14a41c9855508aa11bc08580891a620acc34d81170ee20f3c4088283034a08241d88277034101a62cd8007095a008c0c6865d0006190c18f82bf0b3a14a41c9873b0c32015c23583ad03c61154237858302160224096814a8013001c29486430e7236dc0ef800880cf0ebc2e740579e96445a028c213196101360d283af0e7606741c982811212010446240438fca1dca020c54b0186153c2b382f5026d00ce2cd836b0fc100be1c98f7a8047149c003c59b0726008c02080330af206340178523000e2ac46218337074e076c2a4835706ba1a6c3e080430cf623bc0f4850d0afd010e2bc851b252a0c442298460800f001c0178523150e02140218013000e008c287802f0a462d7435c8c8109ce0a92021c007005e00fe2918d24805f00fc011804d0a1e098c02081b100ae0e4c01781ab20b100be2cd803f004600cc28782630a5e15e45588c43066e215c47d835d18ce23bc017807103d24a041b89301084100fe2cd8023006614bc02b818d0a1e0e4c0218ab118860cdc1d381db0a920d5c1ae803f104212cc178802f0d420bac192848b01f2072425f843704da0d8201fc59b0046010c621835d00660e4c5588549066e14bc02081b100ae15e4287885718ce23bc3cd81e90e6e1bbc03385c50abe0514077801306e211bc1f4803e8087008c02081b10a1e0e4c0ab806d0356108a019c0230a1e010c0628ab100a200cc291806c80a301040118043018a2ac42878d190df6054c4878393010a3d7c02881ab036101460118043018a2ac428780070a462d7409d8c8080870e4c021852300ae01440348723009a42fc7e680f71ff901361c9804d00a501a601180430a46143c034879b00da0cdc1d381e718cd01a601180430a46143c034806d81ce033a034c023152629ec021852300ae2ac419b8a331426004c0598fba80a30e4c01180430082148c0d880570a1e032c0c780510d42287c549858d027a22bc3f987a30a0e140c50980e70a6e0bfc07940518382008a021c0230a1e00cc0218565006602140038041072600dc7a880af1611010e01181ef00820e4c39185ed01d2014415f84fd0f1e010c07b878080a3010434d83930e4617b40038203040a032429d81bb0026312a020c59b0046143c00383930af61b54956822502f21b5c0328b5d0cba19c400180410a8247ac02884d9028a249406a8f8a80a3008c0038225150d010601182bf0dae0c9c956839300824cfc007801708920234085404180461b5c32e8003044a14bc2bd8179064e4ab436a875f0a22048a011c02300d2014417b80410d061b54062812280a3166c01182f700821a0c3af831f0b3a236432b8f6509c2167a020c59b00460bdc03480070726014402b852f007201042708efb05a101060118069000e0104028803900ae0a041c9808523963dda028c52300590106140802305ee01a41c985f10cfe1a04085890f006e1c5c021402380d201b429180570046059c011839300da148c02b806911b20c7406683170d4201bc09980408047008c1c9806d0a46015c31c806911b2081402886d500e60c7406680c502ee0c042578fcc80a308140a28023072601b4291854b00ae01a4484828103da3ff485f90d510d203dc00983b70f9e127c6624023872601b429180570c7201a40d288d9033a029406680b503fa081402882d3011a4c041a780470afa1c4c0b88022819b0c743418316816b01a4036852300ae059a052c59b034a065c036852300ae18e431f890100d2167446c806f062e0c7445b855f0eba0af4486816680df0e4c036852300ae01a40378909050200dc05780851f9a243c7bb406f872601b429180570c7201a436a81b7018a0cb403782050d4228cc53d8a1301663f32037c39300da148c39d86d5018a18e4039805700d2177c0338013060222540428f4e80cf019c278829c80db166c31c863f120201a42ce81a511b2001c297802d00da065c03780a5036e249487040a58b360d440d68317116e47aa037c59b0d061ce41ed835080db18e4003863f034a14bc016807300d20e4c5fa833b0b6205dc36883510b8a130c03680a50a762a1a036c0690c72001c0d2852f005a01cc5fa833b0b6205dc36886d5072607bc062829d040604a2034c59b034a001c034863910760ba40d08355075e0ec4036802d0daa01cc6cc829b0d1101b63b780698b36069415f861b102649dc0d083b105750146036806f0b9d0106291887900ae152c5288a130602299c12b82f30a6a176a019c007150d00b63b98cb4804716c486a40098d061ce46db826126961ada003c033005a0024003863909960e4c2ce805100d2155422981450a82008c17783170082) (ReplayFast.packedGroup 6 0x25e0038643063e0afc033877f034901be0218021000e190c15f84ad072601bc03381a5066e310c6338211072207ca037c59b0042012c0218017000e12b432e80030c860afc34e831f0b3a008c2948393019609d445b836307960f44194921526a60844183869900e606dc19b876510ce1b942a5806f000e14a43218a7b1466232c5098605016602a4541406f800e190c1c983cb04220c6c06286b90e0a1c2c1a5874f0baa09ac20d80a92451012e2cd8043002e008400384ad0cba000c32182bf0b3a008c2948ab1034a019c45b804b08ee02942af404b8042001c25680230c860f748af83628087005c01080070c860afc011852900961b541a6824300de025404d80430082238a021c0230362001c39d85290e5204fc0218097192d010e0ee8a5b15b62f94631828b0085026e00386430e82071c2d84097804606c439d8729027e1df4632409580461b540d88021000e12b432e85290a1e033c03683470186238c05788f30dee1d0c1b782288097005c0108007095a190c15f804b11c901be0038643072601ba025c0170042001c32182bf095a14a41c9867d0486012c037c7eb1b96042a025c021000e14a432182bf002e12b433e824300461cec1c986b900960d5436e804d0a960314037833b10220adc03981950bf6186c06488df0103059413e834a80df012c00b804d076606743b280230e760e4c02cc05901ce1ddc86f4059800e10b401080c50046152c39d864307261ae429d80130c5a0d2c20d88bd22e21e32026c021000e12b432e859d004614a428780cf00da05e41a388e30e2e0514249805916b9012e2cd8007095a19f43af865d0006167401185290726012c2e781a500da05e403283910e460efc04483bb0672027c87b404b8042001c2948643057e005c256867d04861d7c32e8003063e16740118a37116e0d8c019808b06e620f41ca8391049d005e2cd8021000e12b432e80030c860c7c15f859d0686005c13c8925089e012c36a80730cfa06dc11087d508d60e440eb404b800e14a4011859d095a19740018021002e24940198643057e0c7c2278279009a0c6402586e6809b166c01181b1000e14a42ce84ad0cba000c0108017124a00cc32182bf063e113c065804d23de082c10480830116457c18d870d014e2d740d3805f800e12b432182bf004248ec2f8852923ce008c0d8865d07261dc4067812d0bd6225443f404d800e190c15f831f089e09e41a184ad0cba000c1a6823d089a240410483e70675005e2cd800706860084256865d0006190c18f82bf0b3a008c026842f01720c0c00b8533041e082c22b80010be611ac2af82330b321bac36e85b70286119a026c069000e051401084ad0cba008c1c9804d0daa012c0d8873b0b16017c01b844b03561ca427d87a901861d642b88e43209a3fac07b92f080d3166c39f405f800e008c39d8021095a19741c991010362162c1c983470f52030c22587590ae23ff477b90bf20b203dc27f92f0809b001c1a18021095a1974001859d072601342cc806f00d201cc0db805f0b620cec86a40698b3601a401080070c860c7c25683930d3217c4085808b0e1a06ac1c9905880df166c0038145009a1664034858b06860084256865d0c860c7c2ce852907261ae41fc806f006e479c34c91ef089617c4085808b01921c340d5872901b213ec32080c305fa15c4721904d02c24bc2037c5990cba000c1c98073036e017c2d8833b10ea414202fc59b0ebe0ea4032839100bd01a62cd8007004212b432e80030b3a008c294854b02b606c41d487710d4a1db42f7872100bf1bac37683e4809b008c39d885700ce0692010c18d000e01341a189010042017c1f980bd095a19740018643063e0afc2ce80230a5201a40378033010209e404d844f012a0dcc21d852d0d2102062cd8007095a1974001804d0856167402f83f300d201bc8f58643043a0084386868300460d7c29480810b32009443281a501461dc406781ab0c82238c061822911e501362cd802100be0fcc00384ad00460d7c32e80030c860c7c15f859d0a520e4c02b86b71e961874264804d02160254044845502fe00cc1b283190b9e06ac1368dd8812b001c321839302160254044402180be001c256868300460d7c32182bf0a520e4c35c80970c3218743558d551b42013406687290c8203648268021208d0366003864307264182066c0070c860e4c35c8501219a42b488691150e9e008204bc59b00be0fcc00384ad031a19740018643063e167448080290576131c2af806900dd017e0038643057e008c02f861b012e00648bf40978b36001c32182bf00be008c13a842f095a1a0c1af80bd0726025c05c814506060034105820f0e1a458c3b883350502069c0d580d51fd5025e0038643057e186c18f86b680bf166c00380bd095a19740018643063e0afc2ce80230a520e4c0348097009a042c02f808908aa3d2c2648efb0abd017e34180070c86033406c805f0411036600386430726042c041835f0636368406c850f066e01b448181ab1fd1036614081a51212019c020841709ae430a066c01f000e190c1c9810b043a1a0c0ff81f5017e0c546d080cd0a1e01b416089031fd10336003864307261ae414089090a7601040098fff220a430c19090a4809b001c2568683017a19740018643063e008c294843b14c6033400f822301b2)))) (q (q (ReplayFast.packedGroup 6 0xe4c341801d0a761eba00cc0c50a76232c13e8f908023003419d85b1000e14a432186d50f5e0ddc0418140801b00040038643057e005c1c981e3001a06940cb8151028e151c03e821f099a022410e83cb0415003600081e3000e12b4321833715621f52004c0070a5204b400b80070a52002419a852708b9002600b810d000e14a432191e51ad21e0a000c009001a008c0008017034a065c09980070a520e4c1408909015e00b42228121017a00645cf836d01ea3f8a000c009004606c400680070a52242401680a907a2001c32180010b7e0aea000c017001a06940088023000e007c05e8027028e14a432184c9057e166c00b800d034a00440118007003e02f40138147001224245cf8579050214a495a88d90266190c1c9807d26ba087408586b7013202fc0418d5508e605fc1b6803306ba000426b877305ce0b0c708401f8b360e4c00b80070c860f8c0048529004600344848011256a06940cc88d90d72031468c8037069a05642b984ad057e08fc122824704ce0a9c16285b9099217ec04180c9055608242ce855f06363c4c71080c100760592008c007002202f400480230362005c00681a5032e04cc294864307260a044848b9f003200841f1801f028a051c2c5873b00823e3405b80d70ee62fa2010c00d0046001c0048909036214a41e880a90059007e00383930d92115404480251f2a015401e4019802e001c2948643072609c422e810d23ca35a402781c30e4a042a008c0090046005c00681a5032e001c294864307261ae4008845d021a47946b4812d009e0cd401582b7041a0c3414088c51faa03242ff81648023002401181b1001a001c29480110dee00644848b9f018e00b200cc0070a5200240088d5500464a0434d800d0726038c48480411fb50046004800d0022041c48480190242008200cc0070a52190c3b981cb19610046004800d002e04cc0038529002200564848b9f0f8600b2008c009001a001c294839300260f0c1bf8f94801b001c2938007095a190c15f850f0012005c294876b05e20cdc0ed8ab11886474c34d87d509660d5c186807b0c3a02c40da8019001a3b440098fc4801b005c3b58ab1066e001c32184ad03b61f541868c430a1e0bc48e9852900121a6c15f861d00f60d5c05881b50032458c108808306ea12cc0998d2504520db40308f9a8013005c003852700120e44621876a8013002400b80070daa03141c98529002209f400691e5002a007c7de83b71f6500861c98f94803f09f40628393055a3e5200ac6d5001209f40068011034a236406280130b36005c0cc80070a4e1d7c2bd85290c863efc3a787491f8a3f1c39d811301be0c2c266876d03c1003600380170a4e004446880090daa0314006400f8ebe203a006c0070116003400780170a52190c1c98723042213140e688cb06023e42008c007095a0c6c00b81a50332001c29388d900120e4c46886d5018a1d7c09985290c8619c4008800f001a1e5c045822302220c2419a82cd06e61db439188cb0c0a08c2008c1a500220c6c00b8199000e149c46c88d100121b54062875f0a52190c1c991e5152e0f8c0ac8111004a0c2419a9163002a0dcc05083750eda155412881b7057e1b540048019002e04cc00385290d3a3aa4041816d0fb61f743e7884d003e232c0cf82c305f636241ce401f800e190c30281810d4d006600385290c8622542768604802b1d7c2bd8359013e066c36e4011802e066446c86d50ebe007c0088019028e0cec37f83950ce2088c00a40178b36001c294864307261ae4011859d095a0afc18f865d0006008400b801f002200640ae8d1908ae46f4085804d03fe07e402182bb1e9603242fd85b30c32012c3af86d50abe088c08781150432237c2a5808f056e0202025c59b000e190c02182bb002e3684026801f063e008422b8d19095a197400182bf0b3a14a44728d5508ee157c087804b066e0252025c1a500ce1cb2021c0070a52005c25683430086012c1408017000e190c1c980210a5200440ae801900460afc8de810b009a07e425683430086012c0d2806904e609343738215019606c40a28d190d3a015c394813f01b9015e0d8858b068e030c4718387039d012e01180070a5212b400b8343008606c4026831b0c860e4c010801102ba006415f91bd0216020c32e850f066e1dc4067806d025a012a026c017003e001c321831f0042115c15f84ad0b3a14a402683430086015c0d28857009a167400384ad0c860afc18f8021002e007c22b83430a52010c02b81a50b8e0e4c008815d0032008c8de810b0106051468c80cf00da017c1a388e301fe2d7202bc59b0cba000c0038643076201a413b8209000217cc8f7855f00521bcc11e404d802e001c321831f057e008c1c98da1057602ac30c80570eca1b54026805880af166c00b801f000e190c18f802108ae12b432e80030b3a0afc15d861d041200042af810f1b4202ac1c985290022057400c8023237a042c04188e5012a11042d8814080970d1c0d58134808701cc0db812d098e421200bc043002e008400384ad0cba000c32182bf0b3a008c294806f012e22dc019804b066e07e40d283af00ae0c62025c0070a52008c2ce84ad0cba000c0108643057e010c04b88b700660c7c02581a5075e113c187404b808600840258007012e12b4321831f057e310c0ed8391067d) (q (ReplayFast.packedGroup 6 0x32c0044003815e0694007800700c200c401282ad00060e145ce847f00f9000e03080031a1d00c6003803b198d000e00180b10012040401880be800711fc1518003194900ee43c8d0f06f6316c08f803b08fe0a8c0018cf880770dec0108009017e14a4042400f800e003c1d78d0f001a13e401d8529037a0a443a2403b998e0096006802100b60dec6928093024215bc37b81ad0dba11c432e839718b600245e887bb06920622007c00d192e04fc27c873b001e343c01281990076013481a803f055901360068c97027e23a401fc323042d00ee00684f90a5213d40de829101d10096006813f09f21cec806906711c6047c0908234801f0e4c007803b0049003e68783af001e0134201812d0a5200fa026c00d09f211c438882db0239003e1d7857b1a1e05ec3af800d09f2053401f8529025a11a48f28471072a003c154871105b6089c329840b01aa18ec10e403f801a13e40de8291260203a201dc119001a13e439d8c97027e00ec833845d10f21bf201dc00d192e04fc27c803e804b003464b813f09f21cec01d80f5004a035c17a804d10f21bf419d9052807f238c474837b016e0c8c4284031894e0212001c65d0005003601881b1007e001c0618097017200346878d3f00e6038c58c4097812e0e9400685270169025e065809701960e8c00680730b1e149c06f400d8046003405c80cb871e310c64b400d801a030e287809c801b007c00680979a1a2fe41d48771188a05d457f400d82761b1400f8d4d00e6163c3f887f50fe61f3c3d287dd094614e42938b191132025c291800c812f02140908168807f02bc018c0310a96148c03081a5007e025c03ec2a30cba343c03e8cf90006030c1bd887b196a1fb40c140978162225404b81830fd21f3c3e6884b00be032c0808bf501fe325a080ccab0076329428a8b9c81ff0dec1cd409799fe013467385151771018602d8ae6807f03fc02d8061019611fc07f83790162149c0048085012e15bc01f406180c203fe293847f01622b9c5ce8085070a01d405f85230559018623f81a506f22fd4058805b0012149c0428061017e1f34090884f0a460e6c63e40b59a1e163c03980de8063001c0188d2d0a4e11fc28786d70cba148c58c8bd100ea0e1401180ff014a02d45ae40ff99fe02d60428121017d0296011838500ea03ec15a809880630e4c28786d70062006c17680ef016a0074802407d814a016c0378cf880b7081c012400380fa40fc06140018002016c00140fd8852000a07dc237000501fe000807e8063000c000803081f300040a440d38002034a07bc14f000503d6000812680170004005405d80020172079c00106f903c60008727000503b60008e6881d7124c00140e986d2000a073c3e900050276000809c81cb000432240e3a26a000a070c2d70005037e2ee800281bb155c00140db80020d6a06cc0ff0005035e00084bc81ab166c1f24085810a000a066c0010c6903260008558818714940014077800201da05fc3e1000502f6000847c8177246400140b98002121a05bc3b9000502d600080ba816700041d040b181ca000a057c001083102b600088368157000412540a9986e000a052c8d70005028e5a3800281430cac001409f88da000a04dc7d1000502663c98002812f03f400140959b12000a047cda50005022e39180028113288400140818b5e000a03ec479000501ee081800280eb02b4001407381aa000a037c0af000501b60008cc280d3000469e406780023482030c1050005017e080800280b30004349405780021a5a02ac0fb000501460008c92809f0004657404d80023472025c0011905010e0008d12808300045df403d80022d9201dc001197d00de0008c58806700045cd402d80022f32015c0011629009e0008a9e804b00045884023852a000a010c2970005007e1478002803b00040784019800233d200bc001198100462b18002801b312c3b88bfe801312ac0014007800234ea001c00d00122a542878a1f1526284c0038a890006148c54340038006003453d8a130ae6004452888990fce22245498009152a143c50f80071512019437b82c71d05004600681db0021005609087c302d60cf43ed8e6d03250046000800d00122a542878a1f00ca1bdc549800314f62a3c52e8139074604ec509857307ee294443c8a87024212040c94009800217a454940038002000c1da88a68007000c004800d8002229a004ca930002002429385791426003454a847f00ca28cc37b83850a462a1c1e687e711123a0c1e880110942191430b80db269500461c98a871426004c1eb8083066e12d2006c0010bd100260008a8f1512143c50f8a130862001e10d8a8700ca21e437b8a51023e01d2001ca670a1e2a4c52e8a1f0002284c5478a810b1e076408f812114a20ae45434001800e149c0008007068600340398771050200540008007028a00343b8854b0b16004400b84ad0cba000c1d881d30012009c0cb834300e604cc29483930a7624240098051173e010405b4015800e000400b84ad0cba000c00680110762074c1a180730a521dc4099831b0029002600b8011032e00340048001000e0d0c1e7833502a2151c94082e28023000405a800d800e005c00680110a4e055a008c017000e003440280090a520e4c28785b10676004400c800d0a1e0cec2d880170002001c40284ad0a52) (ReplayFast.packedGroup 6 0x40048007002b019404e400f8012003c29180110012003c2918263000e0cdc0298c6700e207f40468047007100460678001000608ec5b1400f800200245ae85ed001e000c000856f0012020c003801307ae0304599838506720a340e38b24801f0004551400d8002000c0048083004e00f41c480148013143c003c009000e2baa004c003000e1e1c015400780060024006800f0a9602bc00387870a5232d412980c70bc630ca004c00f0a9602bc1ba838106f60e143a986dd18662e8437b87190d1e32d400486ad01f90036001800f0a96001c2418085001a00bc02e80e70121003600380af0022005c23f800c802f00640078007034a07f410280cd01da006c02d80bd0c8e236c00b82d30a9e01d47dc401b8726432200cc00f000e06940fe8205019a03b4010801f00460b5400bc54b076209fc46d9159032e2e2c2a7817d0f6100464878017040a005c0768003002600447e186c51f5d005e00184830035003e0018007001e149c2418019121e005c00dc01107263f5200bc5270a4600642f6800f121e02bc0728203002e048406d8393072e225c48680f68033000c00385270a460214241800f005e1e1c4138ca7004a32d200bc003000e148c1028cb507260cbc01090b280230114001400f8a4e000c0088007010a148c3c3800f17420e1400ac01307ad00360018007090600341c990c4802311fc057400b824219b445840078016001c05980168017000c003877d00d1001e0368003000e0cbc005803700ce15bc12980c1007e152a005c00b000e11fc23880190dee02543f387dd1112019c001832f024222c400a80108017000c00380130016013c07880330ade04840c1838507ae1f9c042888900fe12e400ac5270a95002e0018013000e0dec03380d3001a00b43f287e900ea02841a48817006e1e7411c40078a520e4c00580028003000c00080830081000601d80150062001c0c58043094e0064075804d0cba1a7400080ef0e621b5c00d80aa8003062c0d28031000e005401d8043094e0064075865d00de01cc36b805100be031402a804b000200da02fc00300263e2202ac1c71c5d014600a803b0086129c00c8031000e03ac32e86d70096000419c8036809714a401d4043800600ec00380730026010c7fa85290316001c03981a5009628d47f1404b802a0ce40644043831603bc02581a50752018c8cd9153007614a40958527064a010c00a829300aa061c927922509c6021c23f807901e60f744a5404b8006062c00380ef002600540188019107201bc0758fbd0cba06941de86d7228a02aa021c0030083004c01d80150062001c06c80190a52149c03980a7008606c41eb847f070a010201dc003002a001c0c580850026139c01d856507263dbc0d2833700a100ee042800700e600ec1c98f548077000c042800700e6004c05384e7002a062c1c98ff5040a0694800833706721d243a7804b2012401c2918aba8037062c16c4015800600543bc80310036149c29481b10436349a00dc003002a1cc401d801b071e004c003808509ce000c3bc8c43193100fe29380848077001c01880730b1e01d40528023007d006e22880158006004c01880070b1e00541d191e3027603ec3f987dd01ba006c23f806a8037000c0188013002a001c03983f70076062c39880611882006c19c80ef0c9600747fb40158316017c00a81a500c300ec01880070dae01ec5d840158006017c03080130062001c03987310dae019432e86770dee02945c9806b010a029c5e18523177a15bc00a80c102662e2434681b280d7000c01885270a522f0c10d8bbc80c3062c077806100d6069401880070dae2de403dc65d014901ae00380730b1e007c07084a71fe5018601d800701a22fda02fc003006200ec00380730b1e11fc151865d00362fdc1d2869f003e230c05d861301c21fdc3f887f50a72150c1a087cf103e1e9446a818504d21004367815f00d61d242fe401b88fe006c004405b8f0e000a026c031000e01cc2c7809b241a0cf444187f9011100fe04080990d7a451a01dc031000e01bc07586bd0d96026c19e808e806300ac0018731000e01cc3bc8b1b00ca0e440188afd08fe2ae40118289157e00ec3fa87cd00f602143b884a70a52149c6218abb11c6433201dc0030e62001c3bc8b1b00622bf423f8ab905122afc039858f1a9a064442f8adc8063001c039858f07822afc00d8ab9093a008c051805f06920cf43e58815013d001e0038b00804b0f4c04283931ee5003e0018cb50f0e019a004c00309820062003c009000e000a004c00f001221e42918bb5070a0a12007c0091a02003c03a8bb4801f000c009812103061f9c00787dd0a4e0046042816e801f000c10d8d02801b03e40108023174100260018007059e000c151865d00120244671801b00222fea004c00308fe001e28f82ce8007343c001850f16d62c6400780250a52000c004847f000e003405487f1110e019437b86d70cba22c40528bb8804b000c00486d70cba2c640758cf8801f00342c581bd001e04f403980a9086a1fcc2a18848801f000c2878b6a8013002406180028013343c039800d01521fd43d28009024a16342948b191a7e05cc6924009963200241c48d3e80132c6400680a90fe21f3c039858d1c8a001c69280090d8a14a41d180de8013000c58c800d01521fc43e78d3f093e))) (q (ReplayFast.packedGroup 4 0x148c00840038006004c7b7400d800e0cdc0008007074e101c061400b8002168a002c0070a1e0004002812d000e13cc00a4005800e0ce4006800b0a52005c16e80070a1e0034786924b00360124002800f01b6004494083c6800b005c16e8f0d00360124003850f001a492c00580190009006e0038771001216f4558883280331b5c38885bb002207a40e84005801200141084017800e1dc4287800d00160024032836f0a523c34024924b001e129c077808a800b001421c86c90da6114c02c400f80020024132807700ae3e847a981631f81002e003852f09e2143c00580cd078e0042005c0070672002a006c0030002001c00b82db0a1e149c04280090ee2004c056801d1ee1002e001800900260922004c00f0a4e000c0008009003e2d74003801900ca056c006800b071a1514008400d800e002400f8019238e006c096838d001a004200dc01f146a001a006c2a905c20742005c63700060004003801900ca0034004808300261de40058aa08033003c293800f0a52001c00d873b074e00641c68333077d00669a5801880370024003801b00220e9c00f802110a6471c1578337062207d416484070d35008600f80070012006c00883a70262077c34d934b0dae17bc01482b10625007e294800e8037149c00740198d36077c1c88034802f) (q (ReplayFast.packedGroup 1 0x143c5ae800d0016149c008400b800e143c0028009010a002c7ac40038002001c287800d000a00243b585230a4e2d740428f590006002e19c800a801f) (ReplayFast.packedGroup 0 0x1c980050012000c38480070a1e00340078001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37251 : (runProg 6 (evenMask 217) (s37251,get4 s37251 0) p37251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h63 h64 h72 h76 h78 h80 h84 h88 h103 h108 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7146 u40 40),(R u1 Z3 1)⟩,⟨(R u84 Z1030 84),(R (R Z4753 u72 72) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1799,Z5570,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6160,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z139,Z3684,(R Z7523 u40 40),Z139⟩,⟨(R Z1198 u88 88),(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,(R (R Z5692 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2773,Z6412,Z2773,Z2773⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z3982 u72 72),(R Z7774 u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1391,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1391,Z1391⟩,⟨Z2209,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2209,Z2209⟩,⟨Z2959,Z6582,Z2959,Z2959⟩⟩,⟨⟨(R Z692 u16 16),Z4381,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5438,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6006,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3279 64),(R Z6860 u40 40),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z7242,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R Z4799 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1846 108),(R Z5595 u124 124),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2616 113),(R Z6204 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3739,(R Z7597 u40 40),Z244⟩,⟨(R Z1227 u20 20),(R Z5071 u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R Z2000 u40 40),(R (R Z5716 u63 63) u127 127),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2803,(R Z6454 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4047 u63 63) u72 72) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1417,Z5218,Z1417,Z1417⟩,⟨Z2241,(R (R Z5849 u63 63) u127 127),Z2241,Z2241⟩,⟨(R Z2996 u124 124),(R Z6622 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z776,(R (R Z4466 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6046,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3328,Z6927,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7290,(R u65 Z62 65)⟩,⟨Z1138,(R (R (R Z4825 u63 63) u72 72) u127 127),Z1138,Z1138⟩,⟨(R u108 Z1862 108),(R (R Z5624 u63 63) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2670 84),Z6260,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3799,(R Z7655 u88 88),(R (R Z295 u72 72) u78 78)⟩,⟨Z1327,(R Z5115 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z5748,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2845 64),Z6496,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z524,(R Z4182 u78 78),Z524,Z524⟩,⟨(R u29 Z1470 29),Z5256,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),Z5875,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3051 u127 127),Z6684,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4619 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5496 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6080,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z6987,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R Z7371 u40 40),(R u1 Z99 1)⟩,⟨Z1160,(R (R Z4851 u72 72) u103 103),Z1160,Z1160⟩,⟨(R Z1946 u40 40),(R Z5660 u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2743,Z6366,Z2743,Z2743⟩⟩,⟨⟨Z323,Z3854,Z7725,Z323⟩,⟨Z1355,(R Z5141 u78 78),Z1355,Z1355⟩,⟨(R u108 Z2164 108),(R (R Z5788 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6540 u40 40),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),Z4320,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1490 93),(R Z5300 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5964,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6777,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,(R (R Z4707 u63 63) u127 127),Z962,Z962⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z6122 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3439,Z7029,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R Z7150 u40 40),(R u1 Z11 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4758 u72 72) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1815,(R (R Z5580 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6178,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3710,(R Z7540 u40 40),(R u84 Z177 84)⟩,⟨Z1205,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1205,Z1205⟩,⟨Z1972,(R (R Z5697 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2777,(R Z6420 u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R Z3994 u72 72),(R Z7803 u40 40),(R u1 Z408 1)⟩,⟨Z1396,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1396,Z1396⟩,⟨(R Z2214 u44 44),(R Z5833 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2967,Z6590,Z2967,Z2967⟩⟩,⟨⟨Z696,Z4388,Z696,Z696⟩,⟨(R u29 Z1510 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6014,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3283 64),Z6890,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7254,(R u65 Z34 65)⟩,⟨Z1098,(R Z4804 u72 72),Z1098,Z1098⟩,⟨Z1850,Z5601,Z1850,Z1850⟩,⟨Z2645,Z6222,Z2645,Z2645⟩⟩,⟨⟨Z251,Z3759,(R Z7607 u40 40),Z251⟩,⟨(R u93 Z1281 93),(R Z5091 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,(R Z5726 u103 103),Z2068,Z2068⟩,⟨Z2817,(R (R Z6462 u40 40) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4136 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1425 12),(R (R Z5234 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2279 108),(R (R Z5856 u63 63) u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3009,Z6658,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4510 u63 63) u127 127),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1581 93),Z5475,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),(R Z6054 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,(R Z6951 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z7326,(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),(R Z4829 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z5633,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6270,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3813,(R (R Z7663 u40 40) u88 88),(R (R Z299 u72 72) u78 78)⟩,⟨Z1333,(R Z5120 u78 78),Z1333,Z1333⟩,⟨Z2133,(R (R Z5752 u63 63) u127 127),Z2133,Z2133⟩,⟨Z2853,(R Z6504 u40 40),Z2853,Z2853⟩⟩,⟨⟨Z551,(R (R (R Z4188 u63 63) u78 78) u127 127),Z551,Z551⟩,⟨(R u29 Z1474 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5899,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3057 64),Z6696,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5503 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6088,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R Z6993 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,Z7383,(R u1 Z103 1)⟩,⟨Z1171,(R Z4859 u72 72),Z1171,Z1171⟩,⟨(R Z1950 u40 40),(R Z5669 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2754,(R Z6371 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),Z3866,(R Z7743 u40 40),(R Z347 u72 72)⟩,⟨Z1359,(R Z5146 u78 78),Z1359,Z1359⟩,⟨(R u108 Z2173 108),Z5800,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2921 113),Z6552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4336,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R Z5310 u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5978,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3170 64),(R Z6810 u40 40),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4715,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1759,Z5535,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6130,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7207 u40 40),(R u65 Z21 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4766 u72 72) u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1822,(R Z5584 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6188 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,(R Z7544 u40 40),(R u1 Z195 1)⟩,⟨Z1215,(R (R Z4901 u72 72) u124 124),Z1215,Z1215⟩,⟨Z1976,(R Z5702 u124 124),Z1976,Z1976⟩,⟨Z2781,Z6432,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),(R Z4016 u72 72),(R Z7810 u40 40),(R u65 Z446 65)⟩,⟨Z1408,(R (R Z5187 u78 78) u124 124),Z1408,Z1408⟩,⟨(R u108 Z2220 108),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2979,(R Z6606 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4418 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5451 u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6022,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z6906,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R Z7268 u40 40),(R u1 Z38 1)⟩,⟨Z1111,(R Z4811 u72 72),Z1111,Z1111⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨(R Z2652 u20 20),Z6242,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z263,Z3764,Z7625,Z263⟩,⟨(R u93 Z1293 93),(R Z5097 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5735 u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),(R Z6474 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4155 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1435 u20 20),Z5245,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z5863 u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R Z3025 u63 63),Z6666,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4552 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6060,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(R Z6973 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7345 u40 40),(R u65 Z70 65)⟩,⟨Z1146,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1146,Z1146⟩,⟨Z1894,(R (R Z5642 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u113 Z2713 113),Z6282,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z307,Z3823,(R Z7689 u40 40),Z307⟩,⟨Z1344,(R Z5127 u78 78),Z1344,Z1344⟩,⟨Z2153,Z5777,Z2153,Z2153⟩,⟨Z2867,Z6518,Z2867,Z2867⟩⟩,⟨⟨Z557,Z4202,Z557,Z557⟩,⟨(R u29 Z1481 29),Z5283,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2320 109),(R Z5922 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3065 64),(R Z6723 u40 40),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4666,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1712,(R (R (R Z5507 u63 63) u124 124) u127 127),Z1712,Z1712⟩,⟨Z2522,Z6096,Z2522,Z2522⟩,⟨Z3399,Z7004,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z7395,(R u65 Z117 65)⟩,⟨Z1187,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1187,Z1187⟩,⟨Z1957,(R Z5677 u124 124),Z1957,Z1957⟩,⟨Z2762,Z6384,Z2762,Z2762⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3878,Z7754,(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R Z5158 u78 78),Z1368,Z1368⟩,⟨(R u108 Z2177 108),Z5807,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2934 113),Z6560,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨(R u93 Z1498 93),Z5424,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5986,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3206 u128 128),Z6835,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z988,(R Z4722 u124 124),Z988,Z988⟩,⟨Z1763,Z5547,Z1763,Z1763⟩,⟨(R u113 Z2554 113),(R Z6138 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z7099 u40 40),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R (R Z7230 u40 40) u88 88),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R Z4774 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5589,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2612 113),Z6196,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R Z7570 u40 40) u88 88),(R u65 Z227 65)⟩,⟨(R Z1222 u20 20),(R Z5060 u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1995,(R (R Z5707 u63 63) u127 127),Z1995,Z1995⟩,⟨Z2785,Z6442,Z2785,Z2785⟩⟩,⟨⟨Z459,(R Z4035 u72 72),Z7840,Z459⟩,⟨Z1412,(R (R (R (R Z5191 u63 63) u78 78) u124 124) u127 127),Z1412,Z1412⟩,⟨(R u108 Z2224 108),Z5843,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2991,(R Z6614 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z756 80),Z4454,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6034,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3318,Z6913,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7280,(R u1 Z42 1)⟩,⟨Z1119,(R (R Z4818 u72 72) u103 103),Z1119,Z1119⟩,⟨(R u108 Z1858 108),(R (R Z5616 u63 63) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2661 84),Z6252,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z273,Z3793,(R Z7641 u88 88),Z273⟩,⟨Z1315,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z6482 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z516 12),(R Z4167 u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u84 Z1450 84),Z5251,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2299 45),(R Z5869 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6680,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4583,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5491 u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6068,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3363,(R Z6980 u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R Z7362 u40 40),(R u1 Z89 1)⟩,⟨Z1151,(R (R Z4846 u72 72) u124 124),Z1151,Z1151⟩,⟨Z1924,(R (R Z5649 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R Z6354 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z314,Z3843,(R Z7707 u40 40),Z314⟩,⟨Z1348,(R (R Z5135 u78 78) u124 124),Z1348,Z1348⟩,⟨(R Z2158 u44 44),Z5784,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2887 u128 128),Z6528,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4251 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5295 u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6756 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4672 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1734,(R (R Z5520 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z6108,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,(R Z7013 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R (R Z7504 u40 40) u88 88),(R u65 Z127 65)⟩,⟨Z1194,(R Z4874 u72 72),Z1194,Z1194⟩,⟨Z1963,Z5688,Z1963,Z1963⟩,⟨Z2769,(R Z6402 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z359,Z3889,(R Z7770 u40 40),Z359⟩,⟨Z1381,(R (R Z5162 u78 78) u124 124),Z1381,Z1381⟩,⟨Z2189,(R (R (R Z5815 u63 63) u124 124) u127 127),Z2189,Z2189⟩,⟨Z2952,(R Z6570 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4366 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5994,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3275 64),Z6852,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4730 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1782,(R (R Z5563 u103 103) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6150,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,(R Z7129 u40 40),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7147 u40 40),(R u1 Z4 1)⟩,⟨(R u84 Z1031 84),(R (R Z4755 u72 72) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1812 u103 103),(R (R Z5571 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6164,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z141,Z3688,Z7526,Z141⟩,⟨(R Z1199 u88 88),(R (R Z4886 u72 72) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z5694,Z1969,Z1969⟩,⟨Z2774,Z6414,Z2774,Z2774⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z3990 u72 72),Z7784,(R (R Z378 u16 16) u40 40)⟩,⟨Z1392,(R Z5174 u78 78),Z1392,Z1392⟩,⟨(R Z2211 u44 44),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2962,Z6584,Z2962,Z2962⟩⟩,⟨⟨(R Z693 u16 16),Z4382,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1507 29),Z5439,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2381 u78 78),Z6008,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u64 Z3280 64),(R Z6861 u40 40),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7245,(R u65 Z30 65)⟩,⟨Z1091,(R Z4800 u72 72),Z1091,Z1091⟩,⟨Z1847,(R (R Z5597 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6210,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3741,Z7599,Z247⟩,⟨Z1254,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1254,Z1254⟩,⟨(R Z2001 u40 40),Z5719,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2810,(R Z6456 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),Z5220,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2269 108),(R Z5850 u124 124),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2997,(R Z6624 u40 40),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4467 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1565 29),Z5464,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6048,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z6930,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R Z7312 u40 40),(R u65 Z63 65)⟩,⟨Z1139,(R Z4826 u72 72),Z1139,Z1139⟩,⟨Z1863,(R Z5627 u103 103),Z1863,Z1863⟩,⟨(R u84 Z2673 84),(R Z6261 u40 40),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3800,(R Z7658 u88 88),(R Z296 u72 72)⟩,⟨Z1328,(R Z5116 u78 78),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z5749 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,Z6498,Z2847,Z2847⟩⟩,⟨⟨Z528,(R Z4183 u78 78),Z528,Z528⟩,⟨(R u29 Z1471 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),Z5879,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3053 64),Z6690,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4620 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5498 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6082,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,Z6988,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7372 u40 40),(R u1 Z100 1)⟩,⟨Z1165,(R Z4855 u72 72),Z1165,Z1165⟩,⟨(R Z1947 u40 40),Z5661,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2748,Z6368,Z2748,Z2748⟩⟩,⟨⟨Z326,Z3855,(R Z7733 u40 40),Z326⟩,⟨Z1356,(R Z5142 u78 78),Z1356,Z1356⟩,⟨(R u108 Z2165 108),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6546,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4331,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1491 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z5966,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6797,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4708 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,(R Z5529 u124 124),Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R Z6124 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,(R Z7045 u40 40),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7165,(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4761 u72 72) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1817 u103 103),(R Z5581 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6182,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3712,(R Z7541 u40 40),(R u84 Z183 84)⟩,⟨Z1209,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1209,Z1209⟩,⟨Z1973,Z5698,Z1973,Z1973⟩,⟨Z2778,Z6426,Z2778,Z2778⟩⟩,⟨⟨Z429,(R Z3996 u72 72),(R Z7805 u40 40),Z429⟩,⟨Z1402,(R (R Z5180 u78 78) u124 124),Z1402,Z1402⟩,⟨(R u108 Z2217 108),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2968,Z6592,Z2968,Z2968⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨Z1526,Z5443,Z1526,Z1526⟩,⟨(R u45 Z2393 45),Z6016,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3284 64),(R Z6893 u40 40),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7257 u40 40),Z35⟩,⟨Z1107,(R Z4806 u72 72),Z1107,Z1107⟩,⟨Z1851,Z5602,Z1851,Z1851⟩,⟨Z2649,Z6224,Z2649,Z2649⟩⟩,⟨⟨Z256,Z3760,(R Z7608 u40 40),Z256⟩,⟨(R u93 Z1286 93),(R Z5092 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,(R (R Z5729 u103 103) u124 124),Z2070,Z2070⟩,⟨Z2820,(R (R Z6464 u40 40) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4138 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1426,Z5235,Z1426,Z1426⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R Z5859 u63 63) u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3015,Z6660,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4512 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R Z6055 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3341,Z6956,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z7332 u88 88),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z4831 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5635 u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2687 49),Z6272,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z300,Z3816,(R (R Z7664 u40 40) u88 88),Z300⟩,⟨Z1335,(R (R Z5124 u78 78) u124 124),Z1335,Z1335⟩,⟨Z2136,(R (R Z5760 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u64 Z2855 64),Z6510,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z554,Z4194,Z554,Z554⟩,⟨(R u29 Z1476 29),Z5279,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z5902,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3059 64),Z6702,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4651,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5504,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6090,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,Z6996,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z7385,(R u1 Z104 1)⟩,⟨Z1172,(R (R Z4860 u72 72) u103 103),Z1172,Z1172⟩,⟨Z1951,(R (R Z5671 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2756,(R Z6372 u40 40),Z2756,Z2756⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3868,(R Z7744 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1360,Z1360⟩,⟨(R u108 Z2174 108),(R (R Z5801 u63 63) u127 127),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2927 113),Z6554,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4338 u103 103),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1495 93),(R (R (R Z5311 u63 63) u124 124) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5980,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,(R (R Z6821 u40 40) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4718 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6132,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,(R Z7060 u40 40),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7212,(R u65 Z22 65)⟩,⟨Z1042,(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),Z1042,Z1042⟩,⟨Z1828,(R (R (R Z5585 u63 63) u124 124) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6190,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z218,Z3719,Z7552,Z218⟩,⟨Z1216,(R (R (R (R Z4902 u63 63) u72 72) u124 124) u127 127),Z1216,Z1216⟩,⟨Z1989,(R (R Z5704 u63 63) u127 127),Z1989,Z1989⟩,⟨Z2782,Z6434,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),(R Z4023 u72 72),(R Z7813 u40 40),(R u65 Z447 65)⟩,⟨Z1409,(R Z5188 u78 78),Z1409,Z1409⟩,⟨(R u108 Z2221 108),Z5839,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2982,(R Z6608 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4420 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6024,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z6907,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7269 u40 40),(R u1 Z39 1)⟩,⟨Z1114,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1114,Z1114⟩,⟨(R u108 Z1855 108),(R (R Z5607 u63 63) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2653 u20 20),Z6244,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z267,Z3765,(R (R Z7635 u40 40) u88 88),Z267⟩,⟨(R u93 Z1299 93),(R Z5098 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5736,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6476 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z512,(R Z4156 u78 78),Z512,Z512⟩,⟨Z1440,(R (R Z5246 u63 63) u127 127),Z1440,Z1440⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R Z5865 u63 63) u127 127),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3041,Z6668,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4555,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u127 127),(R Z5483 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),Z6062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R (R Z6974 u40 40) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7351,(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R Z4838 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z5643,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z6284,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z3825,Z7692,Z308⟩,⟨Z1345,(R Z5129 u78 78),Z1345,Z1345⟩,⟨Z2154,(R (R Z5778 u63 63) u127 127),Z2154,Z2154⟩,⟨Z2869,Z6520,Z2869,Z2869⟩⟩,⟨⟨(R Z559 u76 76),Z4206,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5935,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z6726,Z3067,Z3067⟩⟩,⟨⟨Z927,Z4667,Z927,Z927⟩,⟨Z1723,(R (R Z5508 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6102,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3401,Z7006,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R Z7493 u40 40),(R u65 Z118 65)⟩,⟨Z1190,(R Z4871 u72 72),Z1190,Z1190⟩,⟨Z1960,(R (R Z5679 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2763,Z6386,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),Z3879,Z7757,(R Z352 u103 103)⟩,⟨Z1369,(R Z5159 u78 78),Z1369,Z1369⟩,⟨(R u108 Z2178 108),(R (R Z5810 u63 63) u127 127),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2939 113),Z6562,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4356,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z5425,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z5988,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3207 u128 128),(R Z6840 u40 40),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4726 u63 63) u124 124) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R (R Z5550 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z6140 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R (R Z7110 u40 40) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7235 u88 88),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z4775 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5591,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2613 113),Z6198,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7580 u40 40),(R u65 Z232 65)⟩,⟨(R Z1223 u20 20),(R Z5061 u78 78),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1996,Z5711,Z1996,Z1996⟩,⟨Z2786,Z6444,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4038 u72 72) u124 124),Z7844,(R u12 Z460 12)⟩,⟨Z1413,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1413,Z1413⟩,⟨(R u108 Z2225 108),(R (R Z5846 u63 63) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2993 u124 124),(R Z6616 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4455,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6036,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3319,Z6914,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,Z7281,(R u1 Z43 1)⟩,⟨Z1121,(R Z4821 u72 72),Z1121,Z1121⟩,⟨(R u108 Z1859 108),Z5618,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2664 84),Z6254,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z283,Z3794,(R (R Z7644 u40 40) u88 88),Z283⟩,⟨Z1321,(R Z5110 u78 78),Z1321,Z1321⟩,⟨(R u45 Z2090 45),(R Z5744 u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2841,(R Z6484 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z518 12),(R Z4175 u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5253,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),(R (R (R Z5870 u63 63) u124 124) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6681,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z883,(R (R Z4587 u63 63) u127 127),Z883,Z883⟩,⟨(R u80 Z1638 80),Z5492,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),(R Z6070 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3368,Z6983,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,Z7364,(R u1 Z90 1)⟩,⟨Z1154,(R Z4847 u72 72),Z1154,Z1154⟩,⟨Z1931,(R (R (R Z5651 u63 63) u124 124) u127 127),Z1931,Z1931⟩,⟨Z2731,(R Z6356 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z316,Z3847,(R Z7708 u40 40),Z316⟩,⟨Z1349,(R Z5136 u78 78),Z1349,Z1349⟩,⟨(R Z2159 u44 44),(R (R Z5785 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6534,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4314,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),Z5296,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5958,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6766,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4691 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6114,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,(R Z7014 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,(R Z7509 u88 88),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4875 u63 63) u72 72) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1965,Z5689,Z1965,Z1965⟩,⟨Z2770,(R Z6404 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z365,Z3890,(R Z7771 u40 40),Z365⟩,⟨Z1383,(R Z5163 u78 78),Z1383,Z1383⟩,⟨Z2203,(R (R Z5816 u63 63) u127 127),Z2203,Z2203⟩,⟨Z2953,(R Z6572 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4367 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5432,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z5996,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3276 64),(R Z6857 u40 40),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4731 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1788,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1788,Z1788⟩,⟨Z2575,Z6154,Z2575,Z2575⟩,⟨Z3488,Z7132,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z7148 u40 40),(R u1 Z6 1)⟩,⟨(R u84 Z1035 84),(R (R Z4756 u72 72) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1813 u103 103),(R (R Z5576 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z6170,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3707,(R Z7531 u40 40),(R u12 Z159 12)⟩,⟨Z1203,(R Z4887 u72 72),Z1203,Z1203⟩,⟨Z1970,(R Z5695 u124 124),Z1970,Z1970⟩,⟨Z2775,Z6416,Z2775,Z2775⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z3991 u72 72),Z7785,(R (R Z379 u16 16) u40 40)⟩,⟨Z1394,(R (R Z5175 u78 78) u124 124),Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2964,Z6586,Z2964,Z2964⟩⟩,⟨⟨(R Z694 u16 16),Z4383,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5440 u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6010,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3281 64),Z6869,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7249 u40 40),(R u65 Z31 65)⟩,⟨Z1095,(R Z4801 u72 72),Z1095,Z1095⟩,⟨Z1848,Z5599,Z1848,Z1848⟩,⟨Z2626,Z6212,Z2626,Z2626⟩⟩,⟨⟨Z249,Z3756,Z7603,Z249⟩,⟨(R u29 Z1255 29),(R Z5089 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2002 u40 40),(R Z5722 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2811 u63 63),(R Z6458 u88 88),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z478,(R Z4130 u78 78),Z478,Z478⟩,⟨Z1420,(R (R Z5221 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u108 Z2270 108),(R (R (R Z5851 u63 63) u124 124) u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z2998 u124 124),Z6654,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4472,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6050,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3335,Z6948,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,Z7323,(R u65 Z64 65)⟩,⟨Z1140,(R Z4827 u72 72),Z1140,Z1140⟩,⟨(R u108 Z1864 108),(R (R Z5629 u103 103) u124 124),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2675 u124 124),(R Z6262 u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3808,(R (R Z7661 u40 40) u88 88),(R (R Z297 u72 72) u78 78)⟩,⟨Z1329,(R Z5117 u78 78),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z5750 u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2849 64),Z6500,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z531,(R (R (R Z4186 u63 63) u78 78) u127 127),Z531,Z531⟩,⟨(R u29 Z1472 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2309 45),Z5883,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3054,Z6692,Z3054,Z3054⟩⟩,⟨⟨Z908,(R Z4627 u103 103),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5500 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6084,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,Z6989,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7374 u40 40),(R u1 Z101 1)⟩,⟨Z1167,(R (R Z4856 u72 72) u124 124),Z1167,Z1167⟩,⟨(R Z1948 u40 40),(R (R Z5662 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2749,(R Z6369 u40 40),Z2749,Z2749⟩⟩,⟨⟨Z340,Z3857,Z7735,Z340⟩,⟨Z1357,(R Z5144 u78 78),Z1357,Z1357⟩,⟨(R u108 Z2166 108),Z5798,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2893,Z6548,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z579 12),Z4333,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),Z5308,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5968,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z6798 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z968 84),(R Z4709 u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1755,Z5530,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6126,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,(R Z7056 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7180 u40 40),(R u65 Z19 65)⟩,⟨(R u84 Z1039 84),(R (R Z4763 u72 72) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6184,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3715,(R Z7542 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨Z1210,(R Z4899 u72 72),Z1210,Z1210⟩,⟨Z1974,(R Z5699 u124 124),Z1974,Z1974⟩,⟨Z2779,Z6428,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R Z4006 u72 72),(R Z7806 u40 40),(R u65 Z434 65)⟩,⟨Z1406,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1406,Z1406⟩,⟨(R u108 Z2218 108),(R (R Z5835 u103 103) u124 124),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2970,Z6594,Z2970,Z2970⟩⟩,⟨⟨Z741,Z4408,Z741,Z741⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6018,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R Z3285 u63 63) 64),Z6899,(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7266 u40 40),(R u1 Z36 1)⟩,⟨Z1108,(R Z4809 u72 72),Z1108,Z1108⟩,⟨(R u108 Z1852 108),Z5603,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2650 u20 20),Z6228,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z261,Z3761,(R Z7610 u40 40),Z261⟩,⟨(R u93 Z1287 93),(R Z5093 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2073,Z2073⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6470 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4140 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u12 Z1429 12),Z5240,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R (R Z5861 u63 63) u124 124) u127 127),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z3021 u63 63),Z6662,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4550 u63 63) u127 127),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),(R Z5478 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),(R Z6056 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,(R Z6963 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7335 u40 40) u88 88),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R (R Z4835 u72 72) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),Z5636,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2705,Z6278,Z2705,Z2705⟩⟩,⟨⟨Z303,Z3818,(R (R Z7665 u40 40) u88 88),Z303⟩,⟨Z1336,(R Z5125 u78 78),Z1336,Z1336⟩,⟨Z2144,Z5772,Z2144,Z2144⟩,⟨(R u64 Z2858 64),Z6512,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z555,Z4196,Z555,Z555⟩,⟨(R u29 Z1477 29),Z5281,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R Z5907 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,Z6704,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z923 84),Z4659,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5505 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6092,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,(R Z7001 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,Z7386,(R u65 Z115 65)⟩,⟨Z1173,(R Z4862 u72 72),Z1173,Z1173⟩,⟨Z1954,Z5674,Z1954,Z1954⟩,⟨Z2757,Z6378,Z2757,Z2757⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,(R Z7745 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1364,(R Z5150 u78 78),Z1364,Z1364⟩,⟨(R u108 Z2175 108),(R Z5804 u124 124),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4340 u103 103),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R Z5982 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z6830,Z3202,Z3202⟩⟩,⟨⟨Z979,(R (R Z4719 u63 63) u127 127),Z979,Z979⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6134,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,Z7066,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7219 u40 40),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R Z4769 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z5586 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6192,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3721,Z7559,(R u65 Z221 65)⟩,⟨Z1217,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1217,Z1217⟩,⟨Z1990,(R Z5705 u124 124),Z1990,Z1990⟩,⟨Z2783,Z6436,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),(R Z4030 u72 72),(R Z7815 u40 40),(R u65 Z452 65)⟩,⟨Z1410,(R (R (R Z5189 u63 63) u78 78) u127 127),Z1410,Z1410⟩,⟨(R u108 Z2222 108),(R Z5840 u124 124),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2989,(R Z6610 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),Z4436,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3290 64),(R Z6909 u40 40),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7270 u40 40),(R u1 Z40 1)⟩,⟨Z1116,(R Z4815 u72 72),Z1116,Z1116⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨(R Z2654 u20 20),(R Z6246 u88 88),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z268,Z3767,(R Z7638 u88 88),Z268⟩,⟨Z1304,(R (R Z5099 u78 78) u124 124),Z1304,Z1304⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5737 u63 63) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6478 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4162 u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1441 84),Z5248,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z6674,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4563,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,(R Z6976 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R Z7354 u40 40),Z87⟩,⟨Z1148,(R Z4839 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z5644 u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6288,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z3829,(R Z7697 u40 40),Z309⟩,⟨Z1346,(R Z5132 u78 78),Z1346,Z1346⟩,⟨Z2156,(R (R Z5782 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2872,Z6524,Z2872,Z2872⟩⟩,⟨⟨(R Z560 u76 76),Z4238,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5289 u103 103) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5939,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3070 64),(R Z6740 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z934,(R (R Z4670 u63 63) u127 127),Z934,Z934⟩,⟨Z1726,Z5516,Z1726,Z1726⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3403,(R Z7010 u40 40),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R Z7501 u88 88),(R u65 Z125 65)⟩,⟨Z1191,(R Z4872 u72 72),Z1191,Z1191⟩,⟨Z1961,(R Z5682 u103 103),Z1961,Z1961⟩,⟨Z2764,Z6390,Z2764,Z2764⟩⟩,⟨⟨Z354,Z3881,Z7759,Z354⟩,⟨Z1370,(R Z5160 u78 78),Z1370,Z1370⟩,⟨Z2182,(R (R Z5813 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2942,Z6564,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4358 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5427,Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z5990,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3208 u128 128),Z6843,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4727 u63 63) u124 124) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1770,Z5554,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6146,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3464,(R Z7120 u40 40),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,Z7239,(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R (R Z4781 u72 72) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5592,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2614 113),Z6200,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R Z7589 u40 40),(R u65 Z233 65)⟩,⟨(R Z1224 u20 20),(R Z5064 u78 78),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z1998 u40 40),Z5713,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2787,(R Z6450 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z462 12),(R Z4042 u72 72),Z7846,(R u12 Z462 12)⟩,⟨Z1414,Z5210,Z1414,Z1414⟩,⟨Z2231,(R Z5847 u124 124),Z2231,Z2231⟩,⟨(R Z2994 u124 124),(R Z6618 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4458 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1555 29),(R Z5461 u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6038,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3320,(R Z6924 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,Z7284,(R u1 Z44 1)⟩,⟨Z1128,(R Z4822 u72 72),Z1128,Z1128⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨Z2666,Z6256,Z2666,Z2666⟩⟩,⟨⟨Z292,Z3795,(R Z7647 u88 88),Z292⟩,⟨Z1322,(R (R Z5112 u78 78) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2842 64),(R Z6488 u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4178 u78 78) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z5254,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),Z6682,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4588 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1644 80),(R (R Z5493 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),(R Z6072 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R Z6984 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,Z7367,(R u1 Z91 1)⟩,⟨Z1155,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1155,Z1155⟩,⟨Z1943,(R (R Z5652 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2734,Z6358,Z2734,Z2734⟩⟩,⟨⟨Z320,Z3849,(R Z7709 u40 40),Z320⟩,⟨Z1353,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1353,Z1353⟩,⟨(R Z2160 u44 44),(R Z5786 u124 124),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2889 u88 88),Z6536,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z564,Z4316,Z564,Z564⟩,⟨(R u93 Z1488 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5960,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6770,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4697 u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6118,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,Z7022,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7514 u40 40),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z4880 u72 72) u103 103) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,(R Z5690 u124 124),Z1966,Z1966⟩,⟨Z2771,Z6408,Z2771,Z2771⟩⟩,⟨⟨(R Z374 u16 16),Z3892,(R Z7772 u40 40),(R Z374 u16 16)⟩,⟨Z1388,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1388,Z1388⟩,⟨Z2204,(R Z5819 u103 103),Z2204,Z2204⟩,⟨Z2956,Z6578,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4368 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),(R Z5998 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3277 64),(R Z6858 u40 40),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4732 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6156,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7137 u40 40),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z7149 u40 40),(R u1 Z8 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4757 u72 72) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1814 u103 103),(R Z5578 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6172,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3708,Z7534,(R Z164 u20 20)⟩,⟨Z1204,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1204,Z1204⟩,⟨Z1971,Z5696,Z1971,Z1971⟩,⟨Z2776,(R Z6418 u40 40),Z2776,Z2776⟩⟩,⟨⟨Z406,(R Z3992 u72 72),Z7789,Z406⟩,⟨Z1395,(R Z5176 u78 78),Z1395,Z1395⟩,⟨(R Z2213 u44 44),(R (R Z5832 u103 103) u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R Z695 u16 16),Z4384,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z6012,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3282 64),Z6876,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7252,(R u65 Z32 65)⟩,⟨Z1096,(R Z4802 u72 72),Z1096,Z1096⟩,⟨(R u108 Z1849 108),(R Z5600 u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2628,Z6218,Z2628,Z2628⟩⟩,⟨⟨Z250,Z3758,(R Z7606 u40 40),Z250⟩,⟨(R u29 Z1267 29),(R Z5090 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,(R (R Z5724 u63 63) u127 127),Z2067,Z2067⟩,⟨(R Z2812 u63 63),(R Z6460 u88 88),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z484,(R Z4132 u78 78),Z484,Z484⟩,⟨(R u12 Z1423 12),(R Z5232 u124 124),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u108 Z2273 108),(R (R Z5852 u63 63) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4502 u124 124),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),Z5474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6052,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7324 u40 40),(R u65 Z65 65)⟩,⟨Z1141,(R Z4828 u72 72),Z1141,Z1141⟩,⟨Z1867,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1867,Z1867⟩,⟨Z2681,(R Z6264 u40 40),Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3811,(R (R Z7662 u40 40) u88 88),(R Z298 u78 78)⟩,⟨Z1330,(R Z5118 u78 78),Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R (R (R Z5751 u63 63) u124 124) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2851 64),(R Z6502 u40 40),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z550,(R (R (R Z4187 u63 63) u78 78) u127 127),Z550,Z550⟩,⟨(R u29 Z1473 29),Z5271,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z5886,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3056,Z6694,Z3056,Z3056⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5502 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6086,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,Z6990,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R Z7375 u40 40),(R u1 Z102 1)⟩,⟨Z1169,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1169,Z1169⟩,⟨Z1949,Z5666,Z1949,Z1949⟩,⟨Z2750,(R Z6370 u40 40),Z2750,Z2750⟩⟩,⟨⟨Z343,Z3861,(R Z7742 u40 40),Z343⟩,⟨Z1358,(R (R Z5145 u78 78) u124 124),Z1358,Z1358⟩,⟨Z2172,(R Z5799 u124 124),Z2172,Z2172⟩,⟨(R u49 Z2895 49),Z6550,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4334,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5974,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),Z6809,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4711 u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1756,(R (R Z5531 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6128,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,Z7057,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7186,(R u65 Z20 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4765 u72 72) u78 78) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1821,(R (R Z5583 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6186 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3716,(R Z7543 u40 40),Z194⟩,⟨Z1211,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1211,Z1211⟩,⟨Z1975,(R (R Z5701 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2780,Z6430,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u72 72),(R Z7809 u40 40),(R u65 Z441 65)⟩,⟨Z1407,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1407,Z1407⟩,⟨(R u108 Z2219 108),(R (R (R (R Z5836 u63 63) u103 103) u124 124) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2978,Z6596,Z2978,Z2978⟩⟩,⟨⟨(R Z745 u16 16),Z4416,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6020,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R Z3286 u63 63) 64),(R Z6905 u88 88),(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z7267 u40 40),(R u1 Z37 1)⟩,⟨Z1109,(R (R Z4810 u72 72) u124 124),Z1109,Z1109⟩,⟨(R u108 Z1853 108),(R Z5605 u124 124),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2651 u20 20),Z6238,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z262,Z3763,Z7618,Z262⟩,⟨(R u93 Z1292 93),(R Z5096 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5734,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2835 u127 127),(R Z6472 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4151 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1432 12),(R Z5244 u124 124),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R Z5862 u63 63) u127 127),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3023,Z6664,Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4551 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5479,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2503 49),Z6058,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3352,(R Z6971 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,Z7344,(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R Z4836 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5637 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),Z6280,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z304,Z3821,(R Z7680 u88 88),Z304⟩,⟨Z1337,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1337,Z1337⟩,⟨Z2145,(R (R Z5773 u63 63) u127 127),Z2145,Z2145⟩,⟨(R Z2863 u40 40),Z6516,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z556,Z4198,Z556,Z556⟩,⟨(R u29 Z1480 29),(R Z5282 u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2317 109),Z5910,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3063 64),Z6722,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4662 u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6094,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,Z7003,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,Z7390,(R u65 Z116 65)⟩,⟨Z1186,(R (R Z4865 u72 72) u124 124),Z1186,Z1186⟩,⟨Z1956,Z5675,Z1956,Z1956⟩,⟨Z2760,Z6382,Z2760,Z2760⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3876,(R Z7746 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z1367,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1367,Z1367⟩,⟨(R u108 Z2176 108),(R (R Z5806 u63 63) u127 127),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2933 113),Z6558,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4344,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z5984 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3205 u128 128),(R Z6831 u40 40),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z980,(R (R Z4720 u63 63) u127 127),Z980,Z980⟩,⟨Z1762,(R (R Z5541 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6136,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z7087 u40 40),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7227 u88 88),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),(R Z4772 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5587,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2605 113),Z6194,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R Z7567 u88 88),(R u65 Z226 65)⟩,⟨Z1221,(R Z5058 u78 78),Z1221,Z1221⟩,⟨Z1994,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1994,Z1994⟩,⟨Z2784,Z6440,Z2784,Z2784⟩⟩,⟨⟨Z455,(R Z4034 u72 72),Z7835,Z455⟩,⟨Z1411,(R (R Z5190 u78 78) u124 124),Z1411,Z1411⟩,⟨(R u108 Z2223 108),(R (R Z5842 u63 63) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2990,(R Z6612 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z755 80),Z4442,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6032,Z2435,Z2435⟩,⟨Z3317,Z6911,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7278,(R u1 Z41 1)⟩,⟨Z1118,(R Z4816 u72 72),Z1118,Z1118⟩,⟨Z1857,Z5612,Z1857,Z1857⟩,⟨Z2660,(R Z6248 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z270,Z3774,(R Z7640 u88 88),Z270⟩,⟨Z1307,(R Z5100 u78 78),Z1307,Z1307⟩,⟨(R Z2082 u72 72),(R Z5740 u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6480 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4163 u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u84 Z1444 84),Z5249,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2298 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6676,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4577 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1624 64),Z5490,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z6066,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3361,(R Z6979 u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7357,Z88⟩,⟨Z1149,(R Z4840 u72 72),Z1149,Z1149⟩,⟨(R Z1920 u103 103),(R (R Z5646 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z310,Z3830,(R Z7706 u40 40),Z310⟩,⟨Z1347,(R Z5133 u78 78),Z1347,Z1347⟩,⟨(R Z2157 u44 44),(R Z5783 u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2878,Z6526,Z2878,Z2878⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4250 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z6755,Z3105,Z3105⟩⟩,⟨⟨Z936,(R (R Z4671 u63 63) u127 127),Z936,Z936⟩,⟨Z1733,(R Z5518 u124 124),Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6106,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R Z7011 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R Z7503 u88 88),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z4873 u72 72) u124 124),Z1193,Z1193⟩,⟨Z1962,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1962,Z1962⟩,⟨Z2768,Z6394,Z2768,Z2768⟩⟩,⟨⟨Z356,Z3887,Z7761,Z356⟩,⟨Z1380,(R Z5161 u78 78),Z1380,Z1380⟩,⟨Z2187,(R Z5814 u124 124),Z2187,Z2187⟩,⟨Z2946,(R Z6569 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4362,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5428 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5992,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,(R Z6848 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4728 u63 63) u124 124) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1773,(R (R Z5558 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u113 Z2557 113),Z6148,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,Z7124,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7240 u40 40),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z5593,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R Z6202 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,Z7592,(R u65 Z239 65)⟩,⟨(R Z1226 u20 20),(R Z5069 u78 78),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z1999 u40 40),Z5715,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2797,(R Z6452 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4046 u63 63) u72 72) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1416 12),Z5213,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,Z5848,Z2235,Z2235⟩,⟨(R Z2995 u124 124),(R Z6620 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4462,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),Z5462,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z6040,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,Z6926,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3586,Z7285,(R u1 Z45 1)⟩,⟨Z1131,(R (R Z4823 u72 72) u124 124),Z1131,Z1131⟩,⟨(R u108 Z1861 108),(R Z5622 u124 124),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2667 84),Z6258,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3797,(R (R Z7652 u40 40) u88 88),(R (R Z294 u72 72) u78 78)⟩,⟨Z1323,(R (R (R Z5114 u63 63) u78 78) u127 127),Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z5747 u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z6494,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4179 u78 78) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),(R Z5255 u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6683,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z905 u20 20),Z4595,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5495,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),Z6078,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z6986,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7368,(R u1 Z92 1)⟩,⟨Z1158,(R Z4849 u72 72),Z1158,Z1158⟩,⟨(R Z1945 u40 40),Z5659,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2742,Z6362,Z2742,Z2742⟩⟩,⟨⟨Z321,Z3850,(R Z7710 u40 40),Z321⟩,⟨Z1354,(R Z5139 u78 78),Z1354,Z1354⟩,⟨(R Z2162 u44 44),(R (R (R Z5787 u63 63) u124 124) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6538 u40 40),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4318,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),Z5299,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5962,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6771 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4706 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u49 Z2529 49),Z6120,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,Z7025,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7517,(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R (R Z4881 u72 72) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z5691,Z1967,Z1967⟩,⟨Z2772,Z6410,Z2772,Z2772⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z3979 u72 72) u78 78),(R Z7773 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1389,(R (R (R Z5169 u78 78) u103 103) u124 124),Z1389,Z1389⟩,⟨Z2205,(R (R Z5820 u103 103) u124 124),Z2205,Z2205⟩,⟨Z2958,Z6580,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4380,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z6000 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3278 64),(R Z6859 u40 40),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4751 u72 72) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1791,(R Z5569 u124 124),Z1791,Z1791⟩,⟨(R u49 Z2577 49),Z6158,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z7143,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37251 ok37251)
