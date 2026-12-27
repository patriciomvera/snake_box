import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 1071971070926241872) (lf 57349)) (node (lf 7046750217) (lf 5829873772398985314328) (lf 1098969576328527910) (lf 7046750217)) (node (lf 53331750395977) (lf 105564659515436) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 8855392030659290234956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268778631) (lf 774708756708950046) (lf 1044909887320358920) (lf 10268778631)) (node (lf 16308920467) (lf 116558433779736) (lf 9076861041537218084932) (lf 16308920467)) (node (lf 5839167561) (lf 864786790799114286) (lf 5839167561) (lf 5839167561)) (node (lf 16443547861) (lf 1130512367248523272) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 963869287243235380) (lf 9002749776382260445198) (lf 46731190542357)) (node (lf 8389107757) (lf 8264925057125391384604) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 9298077846437966217268) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 738675560972320788) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606860) (lf 138549404860488) (lf 7674593214670058078230) (lf 10478164998020038606860)) (node (lf 98531217821735768159698950) (lf 783713201815928862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1008911876090298432) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 1098969578946330662) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 864780748853870616) (lf 1099009161364930670) (lf 1335435)) (node (lf 15772016811) (lf 6420178589958019465240) (lf 891813885987192880) (lf 15772016811)) (node (lf 5704933395) (lf 9371810775139363586092) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 1144030862041055310) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988677) (lf 1008895937332641822) (lf 7674737322161552801800) (lf 11610988677)) (node (lf 134702591025317) (lf 954846689523990552) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 918829986730311726) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 666609718919331852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 17044108140563) (lf 15033720928) (lf 6051207677487115059220) (lf 17044108140563)) (node (lf 8523358271) (lf 123155772080156) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 9371954894725486215220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 738675561106538518) (lf 3178765) (lf 3178765))) (node (node (lf 15100797085) (lf 123156241842254) (lf 6789149506826970382372) (lf 15100797085)) (node (lf 5436416069) (lf 123155906297886) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 1144019866924728384) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 138004547862576) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221568645) (lf 1008913529116033048) (lf 7305577260705321746440) (lf 13221568645)) (node (lf 1062952877763674252) (lf 7822194189957278826520) (lf 1044949469739221040) (lf 1062952877763674252)) (node (lf 7852433429) (lf 1008900880974069804) (lf 7852433429) (lf 7852433429)) (node (lf 7583965233) (lf 9298239993616737894484) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671480971) (lf 94568939372588) (lf 6051207673089068548108) (lf 10671480971)) (node (lf 105565532881048) (lf 7896161310237346398232) (lf 105565532881048) (lf 105565532881048)) (node (lf 6241820749) (lf 9298122879135705120814) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 1130517865075179532) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 954868679756505152) (lf 9002749779680795328532) (lf 13745439023113)) (node (lf 106115624304824) (lf 1080949679992668188) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 14362001480) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 1098963531296833558) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 1135023665269669972) (lf 1107975676205858852) (lf 319523)) (node (lf 44535388872717) (lf 8855355976573503766558) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 112155421147208) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 1071957876786708536) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 864776894858919964) (lf 8560027915313891016712) (lf 2617434119)) (node (lf 1071961176664227982) (lf 9371729699350954491928) (lf 8560181064089500958776) (lf 1071961176664227982)) (node (lf 5839151127) (lf 9298239971626505338924) (lf 5839151127) (lf 5839151127)) (node (lf 16577880243) (lf 698136016694919176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1712269) (lf 107214061289518) (lf 8707800028486463782924) (lf 1712269)) (node (lf 1466539) (lf 8264852999531353325596) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 864790089736650804) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 137998239137806) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10268876937) (lf 112163272884296) (lf 8560172037099036901396) (lf 10268876937)) (node (lf 97926681079912863791333380) (lf 8855401011470265925660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 123159530176596) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 1130538757407031332) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 1080987066810892384) (lf 8781541981979301953572) (lf 1368103)) (node (lf 8707854109071898083468) (lf 7084333445201925619756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 1144030862041055304) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3285391) (lf 1130538759554515012) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286727) (lf 3211649) (lf 1107999867945271376) (lf 286727)) (node (lf 3825508361) (lf 85772107743256) (lf 8707691956389057855526) (lf 3825508361)) (node (lf 12396644407632502292552) (lf 123156845821996) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203773485231) (lf 9298122895628379537484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2885787659) (lf 10940039198) (lf 7231952413996934955016) (lf 2885787659)) (node (lf 31339638579221) (lf 138548666662936) (lf 8781695123058330501190) (lf 31339638579221)) (node (lf 5839069209) (lf 7896071250339426730030) (lf 5839069209) (lf 5839069209)) (node (lf 139104664330421) (lf 1130531058946473992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190675) (lf 1135006073083625524) (lf 8560036925811680657422) (lf 99516071190675)) (node (lf 12953559197) (lf 7084360458003596869660) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 1135006070466002996) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 828747553519894548) (lf 3293443) (lf 3293443))) (node (node (lf 12684861581) (lf 139651063988296) (lf 1071939182068629526) (lf 12684861581)) (node (lf 1035945575395639430) (lf 9371729702649489375262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 918839882334961728) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 101165472088112) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 83567716098072) (lf 6051171642093026263048) (lf 872488965)) (node (lf 59926672416781) (lf 7526983234382605828120) (lf 1098979471933243440) (lf 59926672416781)) (node (lf 14295916691) (lf 963864884029227052) (lf 14295916691) (lf 14295916691)) (node (lf 7584211025) (lf 1144031961552699470) (lf 7584211025) (lf 7584211025))) (node (node (lf 13758734477) (lf 1134993975838007326) (lf 9002902895471056437256) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 1143997876692123672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 9298077843139431333934) (lf 1826971) (lf 1826971)) (node (lf 16577798329) (lf 1130493675819008012) (lf 16577798329) (lf 16577798329))) (node (node (lf 10256777027746147745798) (lf 16107044931) (lf 7231799298206673846292) (lf 10256777027746147745798)) (node (lf 12953575599) (lf 864776895194464284) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 12885491776) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 137998776008726) (lf 3162383) (lf 3162383))) (node (node (lf 1286297) (lf 138546787237955) (lf 8560036937906308562980) (lf 1286297)) (node (lf 4899512329) (lf 7527136360068471586846) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 9298113881832055013440) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 138005084799024) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 1134990677302861848) (lf 675614714117668872) (lf 11074183301)) (node (lf 61026184060967) (lf 9297933715856727310360) (lf 1062977062656868400) (lf 61026184060967)) (node (lf 134704470319301) (lf 7896161321232462676012) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 9298239994716249522262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745353871) (lf 1008900885470511148) (lf 7305649320498383061004) (lf 11745353871)) (node (lf 1007679) (lf 9371900836136794882072) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 9298239972726016966702) (lf 6241755165) (lf 6241755165)) (node (lf 114852565098911132447113276) (lf 1130533258238197772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910025) (lf 963877535526600768) (lf 7674593213570546450452) (lf 1677910025)) (node (lf 680003) (lf 8855355975473992138780) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 17046683720) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 137999715532836) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 1144030862041055299) (lf 8560118002699601379364) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 8265096195010743402526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1080976068271767624) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260771) (lf 891820486613844036) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10134560903) (lf 85767142006812) (lf 6789149491433807593480) (lf 10134560903)) (node (lf 4362477615) (lf 7527082313574408159256) (lf 8707800052675719594040) (lf 4362477615)) (node (lf 65426780905495) (lf 8264952088618760306734) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 698140414741495816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675923) (lf 1080959575597277230) (lf 6051207674188580175886) (lf 1543675923)) (node (lf 2056363) (lf 6420241642551826022428) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 9298023803242437673012) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 891797947900542990) (lf 8523849825) (lf 8523849825))) (node (node (lf 828746454143238280) (lf 13086867528) (lf 8781695095570539806740) (lf 828746454143238280)) (node (lf 117111747289221) (lf 9298239962830412316700) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 138552827412566) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 882796796832153638) (lf 3244337) (lf 3244337))) (node (node (lf 126455515504802) (lf 1135030264486920288) (lf 8781587017975575740452) (lf 126455515504802)) (node (lf 61028197523471) (lf 7895990184446622285868) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 1144031961552699464) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309941) (lf 1130531063107223622) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 734173610880778264) (lf 1071984265065775208) (lf 1204357)) (node (lf 7046897713) (lf 702645109988229144) (lf 8707745999584586399782) (lf 7046897713)) (node (lf 132506252353741) (lf 864785691287486508) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 9371954907919625748556) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7453250302387237781643) (lf 86866250981406) (lf 8707691939896383438856) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 864774696573861912) (lf 8707908152260916215888) (lf 93089501971846011145191444)) (node (lf 6510157849) (lf 9371810776238875213870) (lf 6510157849) (lf 6510157849)) (node (lf 1684411689229664342) (lf 1130534357481406472) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 117110136283269) (lf 12886237248) (lf 7305793436785970806798) (lf 117110136283269)) (node (lf 16980091061) (lf 8264952078723155656732) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 8855392017465150701620) (lf 123709958095056) (lf 123709958095056)) (node (lf 3482023) (lf 936833944576983060) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 963882483530252364) (lf 7674728322658879438870) (lf 1302559)) (node (lf 57729259987013) (lf 8855247890182446678046) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8855355995265201438784) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 108856349163547) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 89620398850072) (lf 7305550239107557474312) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 9371657641756916432920) (lf 1062957271447273520) (lf 90673421184014633310388236)) (node (lf 8929188018558074372242) (lf 1144008871808401452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 1144052852273938510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 878297596391964716) (lf 8781695088973470040072) (lf 1171471)) (node (lf 9002857885867424645268) (lf 8855355973274968883224) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1080959575597367342) (lf 2056395) (lf 2056395)) (node (lf 16510779576) (lf 137998104920076) (lf 16510779576) (lf 16510779576))) (node (node (lf 118208171532423) (lf 17046986878) (lf 6125057704176870785044) (lf 118208171532423)) (node (lf 17114325167) (lf 7896071240443822080028) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 117660629778496) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 891797948437413910) (lf 3277077) (lf 3277077))) (node (node (lf 1843357) (lf 963886879429279828) (lf 828752495148138532) (lf 1843357)) (node (lf 57729796874249) (lf 8265006123018195828766) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 9298122889031309770816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178841) (lf 1130511270958104632) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1105927) (lf 1143997876692082712) (lf 7674521149379438624776) (lf 1105927)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 1071986461069115440) (lf 96218744414351)) (node (lf 134704470204565) (lf 9371900847131911159852) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 9372026976508780085344) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9597722761) (lf 1135001672419401772) (lf 882782497342357516) (lf 9597722761)) (node (lf 1548467) (lf 8855446045267516456984) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 12080185396) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 1130538755796418572) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825410057) (lf 1080971125838446656) (lf 1044916484390125588) (lf 3825410057)) (node (lf 1728707) (lf 1080949679992717340) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 131955086458956) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 1130512369127571492) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044026257412) (lf 1080981565829988419) (lf 7305793448880598712356) (lf 88255274414894044026257412)) (node (lf 130306155323589) (lf 8265105202209998159902) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 117653516173384) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309929) (lf 1044942876092203076) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208351879) (lf 963856087936163868) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 7583703085) (lf 8264952076524132401176) (lf 8560181070686570725444) (lf 7583703085)) (node (lf 135804116066455) (lf 11677532206) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101521842143284) (lf 1130494775062216712) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161191059) (lf 1144009971319988270) (lf 6125057700878335901710) (lf 14161191059)) (node (lf 4362575925) (lf 7895981168451274506268) (lf 4362575925) (lf 4362575925)) (node (lf 8523604047) (lf 1008905279020531764) (lf 8523604047) (lf 8523604047)) (node (lf 8523620417) (lf 1044920335231418382) (lf 8523620417) (lf 8523620417))) (node (node (lf 1286299) (lf 116561319460936) (lf 6789140491931134230550) (lf 1286299)) (node (lf 1026937276495052932) (lf 7084324430306089467934) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 139653010145376) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 936839992360697894) (lf 3359035) (lf 3359035))) (node (node (lf 3825524773) (lf 1135039055815114819) (lf 9003074047650059616292) (lf 3825524773)) (node (lf 100949364644899552838074382) (lf 9371729710346070769708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 1135039055815114824) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309943) (lf 1130534361642156102) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1204359) (lf 810737553325326360) (lf 1130538761970434152) (lf 1204359)) (node (lf 11745468587) (lf 8855139800492854706200) (lf 8781587019075087368230) (lf 11745468587)) (node (lf 131956429430988) (lf 7896071249239915102252) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 963886874261880910) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 86866653634590) (lf 7674728314962298044424) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 8855301930079440338968) (lf 8781713156148537688168) (lf 101716973740181)) (node (lf 1827037) (lf 963865983540854830) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 1130538755527983112) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230218758660702340) (lf 1335374) (lf 8560181040999756775438) (lf 7822230218758660702340)) (node (lf 9298023808193998979228) (lf 10469572636) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827427) (lf 9298122882434240004148) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 1062934734143586324) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 1080976073842098252) (lf 8560226081394077073430) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 10603790366) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145191) (lf 963875879145553984) (lf 16175145191) (lf 16175145191)) (node (lf 3375437) (lf 138002668585008) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630814725) (lf 963859940656201752) (lf 6124985639985762959368) (lf 4630814725)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 1044943972181000240) (lf 130303739076749)) (node (lf 64327135158341) (lf 8265060173910305767468) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722499121) (lf 9371909876321398472788) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961448981879698046982) (lf 107213927022636) (lf 6051171644292049518604) (lf 9961448981879698046982)) (node (lf 3825639449) (lf 963853888912998424) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 9298113871936450363438) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 1130511268005314572) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 107215269199936) (lf 7305649324896429572116) (lf 963853893275631750)) (node (lf 4362543153) (lf 9371810766343270563868) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 139650862661696) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 1130531059885998102) (lf 3408153) (lf 3408153))) (node (node (lf 15101075609) (lf 1008922877850550356) (lf 1044925280483147812) (lf 15101075609)) (node (lf 13758980235) (lf 954849988058873886) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 9371954901322555981888) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391835) (lf 1130517868027969592) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 6789140484234552836104) (lf 4764803079)) (node (lf 855780147877691534) (lf 7822203197156533583896) (lf 7674728341350577111096) (lf 855780147877691534)) (node (lf 1098995421161226388) (lf 9371909854331165917228) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913395) (lf 108862054031430) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924169) (lf 11677491246) (lf 1062926485121531916) (lf 14026924169)) (node (lf 1564851) (lf 9372026936926361485336) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 138550545711156) (lf 14832803997) (lf 14832803997)) (node (lf 8523800687) (lf 738675560569667598) (lf 8523800687) (lf 8523800687))) (node (node (lf 101715094462613) (lf 1144021520621748288) (lf 8781478922788425629716) (lf 101715094462613)) (node (lf 55531042086981) (lf 8265096193911231774748) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 14362001486) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 1130533259848810532) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631049378) (lf 1135024766928781398) (lf 9002893903664964468772) (lf 1026919682631049378)) (node (lf 8117504253868195217548) (lf 9371954882630858309662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 963886874261880904) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309933) (lf 1071964473856475204) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 1134996726765027356) (lf 828737101985349640) (lf 13356032135)) (node (lf 1466419) (lf 105563317338136) (lf 8781587035567761784900) (lf 1466419)) (node (lf 1108003719927611542) (lf 123156980039726) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576181) (lf 1130504670667014152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 107214463893556) (lf 7305649321597894688782) (lf 1220629)) (node (lf 4094074925) (lf 9371720694350722990108) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 7822338320538517733428) (lf 17114603743) (lf 17114603743)) (node (lf 7584096321) (lf 1071941932995690510) (lf 7584096321) (lf 7584096321))) (node (node (lf 1286173) (lf 117660831105096) (lf 8560027923010472411158) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 8855211861385427648542) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 918839882200711232) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 1062940781927301158) (lf 3350935) (lf 3350935))) (node (node (lf 3288653833) (lf 1144052852273938467) (lf 891803990382477350) (lf 3288653833)) (node (lf 62127843434573) (lf 8264952087519248678956) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1080976068271784012) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 1044949473161969744) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 1130534362313244752) (lf 155653)) (node (lf 3825606693) (lf 6346382606463792283672) (lf 7231952430489609371686) (lf 3825606693)) (node (lf 62127843418185) (lf 11543314476) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 9298113888429124780108) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268778629) (lf 878296495940796446) (lf 1062924286098276360) (lf 10268778629)) (node (lf 1089970077883973778) (lf 117657945423896) (lf 8560226107782356140102) (lf 1089970077883973778)) (node (lf 5839167513) (lf 7527136368864564609070) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 936833943771676680) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 1008905283517022260) (lf 9076536752677232869390) (lf 46732801155093)) (node (lf 8389107741) (lf 8855220867485170778140) (lf 8389107741) (lf 8389107741)) (node (lf 1144037465621446814) (lf 963869282075787316) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3219847) (lf 747682760227078164) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 138546787188803) (lf 8781397859094644441110) (lf 85837127663780156267462668)) (node (lf 126458200121538) (lf 8264925058224903012382) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257863) (lf 1080969471201968192) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1130537658029604902) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 864774695835664408) (lf 6051162634893771505672) (lf 1335443)) (node (lf 1417261) (lf 6641539518842936737816) (lf 936849882931986480) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 918828887084433452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211049) (lf 1008923970718318670) (lf 7584211049) (lf 7584211049))) (node (node (lf 13758472325) (lf 1080953531370700830) (lf 8560181037701221892104) (lf 13758472325)) (node (lf 134702591025301) (lf 963853888912949272) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 7822338317239982850094) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365782) (lf 1130484879725854732) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47830836387863) (lf 15033172035) (lf 6124994653782087483412) (lf 47830836387863)) (node (lf 4228243487) (lf 131951865233436) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 9298239976024551850036) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 747682760361295894) (lf 3195149) (lf 3195149))) (node (node (lf 1302681) (lf 123158389325902) (lf 7231871364596804927524) (lf 1302681)) (node (lf 57729796874309) (lf 131951999451166) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 7896161332227578953792) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 130852286480432) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 1080953530968047640) (lf 7674512142180183867400) (lf 10000375941)) (node (lf 1062952877763625100) (lf 7895981166252251250712) (lf 1062963868517138480) (lf 1062952877763625100)) (node (lf 51132995510293) (lf 1080958476085739564) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 9372026969911710318676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 107213927071788) (lf 6125057699778824273932) (lf 11745222795)) (node (lf 499755) (lf 8265096191712208519192) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 9371909855430677545006) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 1044920335097200652) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 954870336271843392) (lf 747678905225494548) (lf 31337759301653)) (node (lf 565315) (lf 1144000075715379228) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 15033172040) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 747687708499165220) (lf 3490077) (lf 3490077))) (node (node (lf 1351843) (lf 1135023662652096579) (lf 7231952429390097743908) (lf 1351843)) (node (lf 59928820162573) (lf 9298077834343338311710) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 954875276826345544) (lf 132507057873101) (lf 132507057873101)) (node (lf 3514795) (lf 1130534360702631992) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 89620667236380) (lf 8707601867903835865096) (lf 4764917767)) (node (lf 3288719405) (lf 98966247473176) (lf 8707755016679445807160) (lf 3288719405)) (node (lf 7986667591) (lf 9372026947921477763116) (lf 7986667591) (lf 7986667591)) (node (lf 16309182643) (lf 1130481580922486792) (lf 16309182643) (lf 16309182643))) (node (node (lf 1712265) (lf 954858784151855150) (lf 8781713105571002810380) (lf 1712265)) (node (lf 1466523) (lf 8855148809891132719132) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 7822284277342989189172) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 828747553117241358) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393365) (lf 5235081251) (lf 7674737328758622568468) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 9298122869240100470812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 131955623329876) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 91269867372582) (lf 3457327) (lf 3457327))) (node (node (lf 10847144907794593103878) (lf 1080987068958376032) (lf 9002902910864219226148) (lf 10847144907794593103878)) (node (lf 61028331806791) (lf 7527055302971760164908) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167084) (lf 1008923970718318664) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309935) (lf 936857584546742342) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954482479139) (lf 1130538760359821392) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 7084252369413516525592) (lf 7305793449980110340134) (lf 7046897701)) (node (lf 12396716465226540220488) (lf 131952938975276) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773452463) (lf 9371909871923351961676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033271307) (lf 10603749406) (lf 7305739390291907379208) (lf 5033271307)) (node (lf 64324987412517) (lf 139648178307096) (lf 8781713137456840015942) (lf 64324987412517)) (node (lf 6510256201) (lf 8265006131814288850990) (lf 6510256201) (lf 6510256201)) (node (lf 9298262528114529304756) (lf 1062934733338279944) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 1135006070465912884) (lf 882783596853985294) (lf 117110136283283)) (node (lf 16980123837) (lf 810733699665920028) (lf 16980123837) (lf 16980123837)) (node (lf 794705) (lf 1144013269854961716) (lf 794705) (lf 794705)) (node (lf 3318163) (lf 882790749048438804) (lf 3318163) (lf 3318163))) (node (node (lf 14832345229) (lf 954875282128011340) (lf 7305739397988488773654) (lf 14832345229)) (node (lf 1035945575395639430) (lf 7084360459103108497438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 7822338327135587500096) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 138001057775664) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 107212584845336) (lf 6124958618387998687240) (lf 1409359877)) (node (lf 59926403915789) (lf 7895918115857467949080) (lf 891820483057057840) (lf 59926403915789)) (node (lf 16309215443) (lf 1008900880974020652) (lf 16309215443) (lf 16309215443)) (node (lf 7584210993) (lf 1144037459110920270) (lf 7584210993) (lf 7584210993))) (node (node (lf 112710479093893) (lf 1144003926154002462) (lf 8560226073697495678984) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 918817892102406168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 954858784151945262) (lf 1728715) (lf 1728715)) (node (lf 16443580601) (lf 747682759690207244) (lf 16443580601) (lf 16443580601))) (node (node (lf 118207768879251) (lf 16912769148) (lf 7674521155976508391444) (lf 118207768879251)) (node (lf 12953575583) (lf 7527136358968959959068) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 112163071557696) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 828747553654112278) (lf 3211535) (lf 3211535))) (node (node (lf 12953297049) (lf 138551552344142) (lf 8707610890496253411364) (lf 12953297049)) (node (lf 57729259970569) (lf 864777995108745246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9371900858127027437632) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 135250333057072) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 1134996726496591896) (lf 6789077433839769534472) (lf 13221666949)) (node (lf 61026184060943) (lf 9371720692151699734552) (lf 1071984262045827120) (lf 61026184060943)) (node (lf 117112149942421) (lf 8265096202707324796972) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 9372026971011221946454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96217938911371) (lf 1080958476085649452) (lf 8707601870102859120652) (lf 96217938911371)) (node (lf 417835) (lf 8855401009271242670104) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 9372026949020989390894) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 1071941932861472780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3825410071) (lf 1008911880586788928) (lf 828743699055116308) (lf 3825410071)) (node (lf 1614019) (lf 9298077833243826683932) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 13690847308) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 828752501791981604) (lf 3473695) (lf 3473695))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 8707691955289546227748) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 8855392005370522796062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1135019264605519944) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309923) (lf 1130512371275055172) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 954852741669879836) (lf 7231871349203642138632) (lf 11208302727)) (node (lf 7583703087) (lf 810731501045317656) (lf 9003074058645175894072) (lf 7583703087)) (node (lf 135804116164807) (lf 8855247898978539700270) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798484) (lf 738675560167014408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570224147) (lf 1135002774548742190) (lf 6124994650483552600078) (lf 5570224147)) (node (lf 2056347) (lf 94568469331996) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 9371810779537410097204) (lf 6376054863) (lf 6376054863)) (node (lf 8523849793) (lf 1130512367651176462) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269787) (lf 116553870278691) (lf 9076861015148939018260) (lf 1269787)) (node (lf 1026937276964839618) (lf 9372026939125384740892) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 139652339056726) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 1130511269750145062) (lf 3326257) (lf 3326257))) (node (node (lf 126455045701766) (lf 1144037461594194016) (lf 9002947946860493013028) (lf 126455045701766)) (node (lf 100949364644900102929465414) (lf 8264925065921484406828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 1080987063388209224) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211639) (lf 1062958374113345606) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1335429) (lf 711652308504789016) (lf 1130534363923857512) (lf 1335429)) (node (lf 7046832137) (lf 7822122132363240767512) (lf 7674737338654227218470) (lf 7046832137)) (node (lf 15101206733) (lf 7527136367765052981292) (lf 15101206733) (lf 15101206733)) (node (lf 1144046262788374702) (lf 9298239989218691383372) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1155085) (lf 107212987498526) (lf 8781478916191355863048) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 7822284261949826400280) (lf 8781695128555888640080) (lf 93091568025198314593337364)) (node (lf 1549285556453179416) (lf 918829986596061230) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 13798732086116386390102) (lf 1098963530357309448) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6641530511650192507012) (lf 12885450816) (lf 7674728318260832927758) (lf 6641530511650192507012)) (node (lf 12684992669) (lf 8855247889082935050268) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 9371900851529957670964) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 1130517865612050452) (lf 3514795) (lf 3514795))) (node (node (lf 10551960965571011592206) (lf 1008918477656555596) (lf 8560172038198548529174) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 9297969747952281223198) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 9298077853035035983936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 108862053597232) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 954852741401444376) (lf 8559928836122088685576) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 6420241640352802766872) (lf 1071964470836232240) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 918828887218683948) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 8265105231896812109908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 25840603750411) (lf 810742501865848876) (lf 8781713103371979554824) (lf 25840603750411)) (node (lf 1515577) (lf 9298077831044803428376) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 7896161322331974303790) (lf 1663131) (lf 1663131)) (node (lf 135256306679992) (lf 828747552983023628) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 711652314142883974) (lf 17046683715) (lf 738671705970737172) (lf 711652314142883974)) (node (lf 17114325151) (lf 8265006121918684200988) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 123158187999296) (lf 1892515) (lf 1892515)) (node (lf 3162391) (lf 936833944711200790) (lf 3162391) (lf 3162391))) (node (node (lf 15101075613) (lf 963886874261880899) (lf 882795691481890852) (lf 15101075613)) (node (lf 7047028745) (lf 8855301933377975222302) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 9371909865326282195008) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211609) (lf 891813891691561016) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1006706695) (lf 711654507528044572) (lf 8707538817509052563464) (lf 1006706695)) (node (lf 131403384971431) (lf 783709902878392344) (lf 1099008059235991600) (lf 131403384971431)) (node (lf 1098999269653364932) (lf 8265105209906579554348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124957392) (lf 9372081019704308629600) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1171597) (lf 1144008874291871788) (lf 891789696731316236) (lf 1171597)) (node (lf 1548459) (lf 9298167903037351002136) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 117659824472116) (lf 15101304989) (lf 15101304989)) (node (lf 1139548160517701820) (lf 698139315632504846) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10330428896601853558792) (lf 1135012670153392192) (lf 1062930883168043028) (lf 10330428896601853558792)) (node (lf 1613893) (lf 1134992876326469660) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 138552156323916) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1044925283906158628) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 1080981571400237142) (lf 7674728330355460833316) (lf 99517413499013)) (node (lf 114912724033677) (lf 8855401012569777553438) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 123151745400904) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178861) (lf 1130531062973005892) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 1008895937198424092) (lf 8707610875103090622472) (lf 13355835527)) (node (lf 62126769446957) (lf 8855247886883911794712) (lf 8707755023276515573828) (lf 62126769446957)) (node (lf 1108007568553951430) (lf 11677581358) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549875) (lf 85221278351368) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 12080930868) (lf 738668407435853838) (lf 12013723795)) (node (lf 4362575917) (lf 8264916049926136627228) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 1080962874132201524) (lf 6375989279) (lf 6375989279)) (node (lf 8389533793) (lf 1130531059349127182) (lf 8389533793) (lf 8389533793))) (node (node (lf 1302683) (lf 117653516124195) (lf 7231862349700968775702) (lf 1302683)) (node (lf 8412670172895966150788) (lf 7527046288075924013086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 138554572243056) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 1130517866820010022) (lf 3391803) (lf 3391803))) (node (node (lf 2617548809) (lf 1135039060579942512) (lf 9076861023945032040484) (lf 2617548809)) (node (lf 1712209) (lf 7084360466799689891884) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 1144046255204073544) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342711) (lf 1098987171132375110) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335431) (lf 810731500307120152) (lf 1071986464089030764) (lf 1335431)) (node (lf 11611234443) (lf 9297861658262689251352) (lf 9003074048749571244070) (lf 11611234443)) (node (lf 1728595) (lf 8265006130714777223212) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1008922871206674510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121271134789636) (lf 954852741804097566) (lf 8560172030501967134728) (lf 9887797121271134789636)) (node (lf 103916265447589) (lf 9298023787849274884120) (lf 9076861061328427384936) (lf 103916265447589)) (node (lf 1810643) (lf 1080959575597318190) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 698136016963354636) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957683957892) (lf 14228414548) (lf 8560226076996030562318) (lf 7822230220957683957892)) (node (lf 1564735) (lf 112160655638556) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 9371909858729212428340) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 1130533258775068692) (lf 3227913) (lf 3227913))) (node (node (lf 10671546511) (lf 1144026466477916236) (lf 8781695096670051434518) (lf 10671546511)) (node (lf 7047028807) (lf 10603839518) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 1008911876090347584) (lf 16175145189) (lf 16175145189)) (node (lf 3457357) (lf 127553751547952) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 963853888912908312) (lf 666607514862911496) (lf 9463472261)) (node (lf 846771849111306380) (lf 774702703623634968) (lf 1062958370958917680) (lf 846771849111306380)) (node (lf 46734814781461) (lf 8855355984270085161004) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161873) (lf 8855446078252865290324) (lf 7584161873) (lf 7584161873))) (node (node (lf 9961593097067773902854) (lf 918828887084204067) (lf 8707502790911056789516) (lf 9961593097067773902854)) (node (lf 4362543129) (lf 1080947480969461784) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 9371900848231422787630) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 891797947766325260) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664902) (lf 918839888039215168) (lf 7674584206371291693076) (lf 963857191877664902)) (node (lf 11806208975238779568176) (lf 918820090991411228) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 13690830920) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 1062934734277804054) (lf 3375389) (lf 3375389))) (node (node (lf 1843393) (lf 1080980469741125716) (lf 1062939679261065252) (lf 1843393)) (node (lf 1053954476615417994) (lf 1080950779504295966) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 9298239982621621616704) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473755) (lf 1044936279022436408) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 7231862342004387381256) (lf 1543626759)) (node (lf 1071961176664260774) (lf 7895990173451506008088) (lf 8707746009480191049784) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 8855446056262632734764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 130852286586990) (lf 16577896691) (lf 16577896691))) (node (node (lf 1712271) (lf 864786796906020910) (lf 1098955282677366796) (lf 1712271)) (node (lf 1564843) (lf 9372080980121890029592) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 139650057355316) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 747682759824424974) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893321) (lf 112155286896675) (lf 9002839851673342902292) (lf 10268893321)) (node (lf 46734412128261) (lf 8855392004271011168284) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 15033172046) (lf 15638241477) (lf 15638241477)) (node (lf 3375405) (lf 1071946881670430756) (lf 3375405) (lf 3375405))) (node (node (lf 1026915284114751620) (lf 1144031964036055126) (lf 7674737337554715590692) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 9298239963929923944478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1008922871206674504) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342701) (lf 1130534361507938372) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1122313) (lf 1134992876326379548) (lf 882780298319101960) (lf 1122313)) (node (lf 11289920812058490978322) (lf 10201137176) (lf 8707908145663846449220) (lf 11289920812058490978322)) (node (lf 1108007568553853078) (lf 131953073193006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 882790748243132424) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004465171) (lf 918833285130903604) (lf 7674584203072756809742) (lf 29139004465171)) (node (lf 4094074909) (lf 95667980976156) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 7896125296833490157620) (lf 15101321375) (lf 15101321375)) (node (lf 1729450434148171840) (lf 1130534357884059662) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 33537050976269) (lf 123156241842248) (lf 747680004737122326) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 9297933719155262193694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 105558351347776) (lf 7986798631) (lf 7986798631)) (node (lf 3375425) (lf 1130533259983028262) (lf 3375425) (lf 3375425))) (node (node (lf 7046832167) (lf 1144052854756982908) (lf 936839987327270950) (lf 7046832167)) (node (lf 53331750412361) (lf 8855247897879028072492) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 1144026463994495052) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391869) (lf 1130531063778312272) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 1098992668690514000) (lf 90119)) (node (lf 3288637449) (lf 6420169582758764707864) (lf 7674674288259443916838) (lf 3288637449)) (node (lf 62128917192781) (lf 116559775957036) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 9371900864724097204300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83572078723204) (lf 783713201077731358) (lf 1071931485487235080) (lf 83572078723204)) (node (lf 1482805) (lf 123155503644696) (lf 8781587036667273412678) (lf 1482805)) (node (lf 6510272585) (lf 864786791201767470) (lf 6510272585) (lf 6510272585)) (node (lf 16443416757) (lf 1130517864806744072) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 1080962877555081268) (lf 747675606690611214) (lf 46732801187861)) (node (lf 12953559221) (lf 9297942725255005323292) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1008905279020580916) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 85222083657748) (lf 3260675) (lf 3260675))) (node (node (lf 10537312397) (lf 138551552344136) (lf 828744798566744086) (lf 10537312397)) (node (lf 117661100425350) (lf 8855220868584682405918) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257831) (lf 1135012667535720512) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 1107976778201088038) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 83567715835928) (lf 630578717843881992) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 86871619387416) (lf 1044936275599491120) (lf 26941055082509)) (node (lf 14430150867) (lf 94563235069996) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 1080981565829988430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11611119757) (lf 1080950779504255006) (lf 8707754990291166740488) (lf 11611119757)) (node (lf 134702322458773) (lf 1080947480969412632) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 8265060175009817395246) (lf 1827019) (lf 1827019)) (node (lf 16577896681) (lf 698140415009931276) (lf 16577896681) (lf 16577896681))) (node (node (lf 10256524826167014998022) (lf 15033983072) (lf 675621311187435540) (lf 10256524826167014998022)) (node (lf 8523341871) (lf 138548935098396) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 9372026952319524274228) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1130494776001740822) (lf 3244301) (lf 3244301))) (node (node (lf 1581215) (lf 131948912164931) (lf 7305658340891777351716) (lf 1581215)) (node (lf 44535120437257) (lf 138549069316126) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 8265096213702441074752) (lf 15906726091) (lf 15906726091)) (node (lf 3178833) (lf 138004682096688) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 1080947480969371672) (lf 8559955857719852957704) (lf 11074117765)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1071971067906097200) (lf 1433647)) (node (lf 64327135043605) (lf 1135001672419491884) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 9372081013107238862932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671480967) (lf 954857684640227372) (lf 738667307924226060) (lf 10671480967)) (node (lf 516147) (lf 8855392002071987912728) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 9298167915131978907694) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 1130531059214909452) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 963875884313002048) (lf 6789149498030877360148) (lf 1677910037)) (node (lf 581699) (lf 7822338307344378200092) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 16107044936) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 1130494776941264932) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 7305739405685070168100) (lf 1368227)) (node (lf 59928551661581) (lf 9371864810638310735902) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 963882476215304264) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162467) (lf 1107986673805738040) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4765048839) (lf 85766739353628) (lf 9002749773083725561864) (lf 4765048839)) (node (lf 35737416622125) (lf 7084360455804573614104) (lf 9002902921859335503928) (lf 35737416622125)) (node (lf 5839052823) (lf 9372080991117006307372) (lf 5839052823) (lf 5839052823)) (node (lf 9224480056519836713138) (lf 698139315229851656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358739894408) (lf 954870335063883822) (lf 9076861010750892507148) (lf 114358739894408)) (node (lf 2056371) (lf 9297870667660967264284) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 7896071253637961613364) (lf 6510338127) (lf 6510338127)) (node (lf 9408965512754617893054) (lf 882790748645785614) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094446217) (lf 10939383880) (lf 8560181044298291658772) (lf 101715094446217)) (node (lf 97926681115943859833552900) (lf 9371909845535072895004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 123159664394326) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 137999849750566) (lf 3506479) (lf 3506479))) (node (node (lf 127005338427527) (lf 1135030262339436640) (lf 9076689887159191650340) (lf 127005338427527)) (node (lf 44535523106831) (lf 783720898397323308) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855504637150434525356) (lf 1080981565829988424) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3482023) (lf 1130517868967493702) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 734172511369134104) (lf 1062977065811017832) (lf 1106053)) (node (lf 7046733833) (lf 702645109585575960) (lf 7674728331454972461094) (lf 7046733833)) (node (lf 12396716473473078771784) (lf 138550008840236) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144046262788374758) (lf 8855446073854818779212) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13624254603) (lf 864780749256523806) (lf 7674674271766769500168) (lf 13624254603)) (node (lf 31339638464533) (lf 864774696171208728) (lf 9003074066341757288518) (lf 31339638464533)) (node (lf 6510256153) (lf 8855301942174068244526) (lf 6510256153) (lf 6510256153)) (node (lf 2023543) (lf 1130533257969762312) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 1144013272338382900) (lf 936826793187737614) (lf 117110136316053)) (node (lf 12685058221) (lf 7527082315773431414812) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 7896161325630509187124) (lf 15101321425) (lf 15101321425)) (node (lf 3326211) (lf 891797948303196180) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 954875276826345539) (lf 7674674279463350894614) (lf 103914386137229)) (node (lf 44535120453701) (lf 7896017198347805163550) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 7896125303430559924288) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 107762541953072) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 918823944382414872) (lf 639585917098639368) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 8855148807692109463576) (lf 936856480001851440) (lf 90671650296583557193433100)) (node (lf 14430134419) (lf 1080958476085690412) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 1135039055815114830) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552835717) (lf 1144001175226966046) (lf 8781587002582412951560) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 7822338305145354944536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 963865983540903982) (lf 2056403) (lf 2056403)) (node (lf 16510779624) (lf 1130494775330652172) (lf 16510779624) (lf 16510779624))) (node (node (lf 118207768879239) (lf 16912449603) (lf 8707538824106122330132) (lf 118207768879239)) (node (lf 17114341567) (lf 864776895597117468) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 12885540928) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 1130504671606538262) (lf 3244303) (lf 3244303))) (node (node (lf 15100780697) (lf 139646433083459) (lf 9002758795676143108132) (lf 15100780697)) (node (lf 7047094345) (lf 7822284265248361283614) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 8265105220901695832128) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375445) (lf 138005219033136) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 1134990677303123992) (lf 7231799291609604079624) (lf 13221798021)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 1099005860212703280) (lf 61026049777679)) (node (lf 134705007206597) (lf 8855392013067104190508) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 9372081014206750490710) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96217938911367) (lf 1080971124496269356) (lf 747674507178983436) (lf 96217938911367)) (node (lf 94905178124558540946620442) (lf 9298122867041077215256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 9372080992216517935150) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703836) (lf 1130534357749841932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1677893641) (lf 1008913531800387648) (lf 882786895388868628) (lf 1677893641)) (node (lf 1630403) (lf 963856087936253980) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 116561923440716) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 882795697320525860) (lf 3490079) (lf 3490079))) (node (node (lf 3557138469) (lf 1008923977362178134) (lf 9002839860469435924516) (lf 3557138469)) (node (lf 100344827939107644646129676) (lf 9298113863140357341214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 1144026463994478664) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178857) (lf 936856485035114564) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355786375) (lf 954848888547205148) (lf 7305658325498614562824) (lf 13355786375)) (node (lf 62126769446959) (lf 7822230218754297856024) (lf 9076861034940148318264) (lf 62126769446959)) (node (lf 118211661586583) (lf 9371756733043346669614) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781667380) (lf 1130493675550572552) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10134659219) (lf 1135002771931029550) (lf 675618012652552206) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 7084324429206577840156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 918833285130944564) (lf 8523604055) (lf 8523604055)) (node (lf 8523751521) (lf 936833944174329870) (lf 8523751521) (lf 8523751521))) (node (node (lf 237595) (lf 116559171977288) (lf 6125057705276382412822) (lf 237595)) (node (lf 954875284410613892) (lf 9372080982320913285148) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944167) (lf 131956428636256) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 891803996086911014) (lf 3162419) (lf 3162419))) (node (node (lf 1035923583015338118) (lf 1144037463741677664) (lf 9076734923155465437220) (lf 1035923583015338118)) (node (lf 100948774286038799349235726) (lf 8855220876281263800364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1135030259721961544) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 1130533262130511942) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 774708756306296856) (lf 1130537662458789992) (lf 1597573)) (node (lf 7046897673) (lf 7895909108658213191704) (lf 8560181054193896308774) (lf 7046897673)) (node (lf 16174948557) (lf 864785691690139692) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788341934) (lf 9372026965513663807564) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 24740957888523) (lf 918823944785068062) (lf 9002839845076273135624) (lf 24740957888523)) (node (lf 93091568025198314593222676) (lf 7896071238244798824472) (lf 8781713142954398154832) (lf 93091568025198314593222676)) (node (lf 1549291054011318296) (lf 95662746697774) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17114783987) (lf 1130537656016338952) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822122132367603810436) (lf 1335368) (lf 8560172033800502018062) (lf 7822122132367603810436)) (node (lf 16980091053) (lf 9371756723147742019612) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 8265105214304626065460) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 1044920335634071572) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399830) (lf 1008918479804039244) (lf 7674737329858134196246) (lf 10551960982613777399830)) (node (lf 5436416071) (lf 9371756724247253647390) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 9371864829330008408128) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 138001997414448) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 954846689523949592) (lf 8781289765007005958152) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 6641602569237720039448) (lf 1098986069003108400) (lf 90673421238059478307602444)) (node (lf 5704933445) (lf 7822338316140471222316) (lf 5704933445) (lf 5704933445)) (node (lf 7584194641) (lf 8855401042256591503444) (lf 7584194641) (lf 7584194641))) (node (node (lf 43432789794827) (lf 864785697394393132) (lf 9003074032256896827400) (lf 43432789794827)) (node (lf 4362543157) (lf 9371864807339775852568) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 8265096203806836424750) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16510681272) (lf 1130504670935449612) (lf 16510681272) (lf 16510681272))) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 6789140490831622602772) (lf 7895918115861830975622)) (node (lf 1144019871287591070) (lf 8855301932278463594524) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1990891) (lf 131954281152576) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 1130517865746268182) (lf 3277079) (lf 3277079))) (node (node (lf 1581209) (lf 963886881576763476) (lf 891802890870849572) (lf 1581209)) (node (lf 5302231115) (lf 9298023791147809767454) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 8855446067257749012544) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277145) (lf 1130512370469748792) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1543577607) (lf 774708756574732316) (lf 6125057697579801018376) (lf 1543577607)) (node (lf 105015105872015) (lf 7527055291976643887128) (lf 1108015258624950320) (lf 105015105872015)) (node (lf 990909030104334484) (lf 8855401020266358947884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506990739664) (lf 9372081028500401651824) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14026924173) (lf 1144008871808360492) (lf 936825693676109836) (lf 14026924173)) (node (lf 1548443) (lf 9371954879332323426328) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 123157382692916) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 698140415144149006) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893333) (lf 1135012667535679552) (lf 1098959680723877908) (lf 10268893333)) (node (lf 46734412161093) (lf 1144000075715428380) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 139651667968076) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 1130531060825522212) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 8560172045895129923620) (lf 125906229502117)) (node (lf 130305886822541) (lf 9298122870339612098590) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 131948912164936) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195245) (lf 1062957274601717828) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208417415) (lf 1080953531236483100) (lf 8781397851398063046664) (lf 11208417415)) (node (lf 7583834161) (lf 9297969744653746339864) (lf 8781541999571487998020) (lf 7583834161)) (node (lf 999917328870719638) (lf 116559910174766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662549) (lf 137997836484616) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 12080144436) (lf 6789140487533087719438) (lf 14161207443)) (node (lf 4362575901) (lf 8855211860285916020764) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 1135006070465953844) (lf 8523603999) (lf 8523603999)) (node (lf 8389533761) (lf 1062934733740933134) (lf 8389533761) (lf 8389533761))) (node (node (lf 1269907) (lf 117658683621448) (lf 7305649325995941199894) (lf 1269907)) (node (lf 1630279) (lf 7895981169550786134046) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 139654083887216) (lf 7986864231) (lf 7986864231)) (node (lf 3473723) (lf 1044926383417786406) (lf 3473723) (lf 3473723))) (node (node (lf 7046750245) (lf 1144046257687216240) (lf 828753594659766310) (lf 7046750245)) (node (lf 44535523156041) (lf 7527082324569524437036) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 1144052852273938504) (lf 62129856700463) (lf 62129856700463)) (node (lf 3449251) (lf 1130537660177088582) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1130534364192292972) (lf 1597575)) (node (lf 15772000427) (lf 9371648634557661675544) (lf 9076861025044543668262) (lf 15772000427)) (node (lf 5839167571) (lf 8855301941074556616748) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 1080980466318344270) (lf 7584211053) (lf 7584211053))) (node (node (lf 11610988683) (lf 954849988058832926) (lf 8707745983091911983112) (lf 11610988683)) (node (lf 103916265447573) (lf 9371810764144247308312) (lf 9076870070726705397868) (lf 103916265447573)) (node (lf 1810635) (lf 1135002771931070510) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 1130481581190922252) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 14362632278) (lf 8781587005880947834894) (lf 7822230220957885309060)) (node (lf 4362592303) (lf 116558702215196) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 8855446060660679245876) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 1071941933398343700) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140077751713934) (lf 1144026463994478659) (lf 9076861016248450646038) (lf 8191210140077751713934)) (node (lf 4899528713) (lf 116558836432926) (lf 4899528713) (lf 4899528713)) (node (lf 131957033582820) (lf 1080969471202017344) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 138004279394352) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000343173) (lf 963877532842246168) (lf 6789068426640514777096) (lf 10000343173)) (node (lf 1062952877763674276) (lf 7527046284777389129752) (lf 1071965570347876400) (lf 1062952877763674276)) (node (lf 7852433477) (lf 9371864818334892130348) (lf 7852433477) (lf 7852433477)) (node (lf 7584161841) (lf 9298167936022699835476) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961593105863866925062) (lf 918828892922937388) (lf 5534689831825006821388) (lf 9961593105863866925062)) (node (lf 12953526453) (lf 1134990677303214104) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 8265105211006091182126) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1130512367516958732) (lf 2072827) (lf 2072827))) (node (node (lf 963857191810515078) (lf 105564055650368) (lf 8560027921910960783380) (lf 963857191810515078)) (node (lf 12953575609) (lf 954848888547246108) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 639048) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 1071941933532561430) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880251736216) (lf 1080980466318344259) (lf 1071946878650023972) (lf 1008911880251736216)) (node (lf 1679437) (lf 1134993975838048286) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630434348) (lf 9372026958916594040896) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3490139) (lf 1130531062167699512) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 10469531676) (lf 7305649318299359805448) (lf 2617368583)) (node (lf 1071952929991475342) (lf 8855220865286147522584) (lf 9002893914660080746552) (lf 1071952929991475342)) (node (lf 1098999269653250196) (lf 9298167914032467279916) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 698134917183275016) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155209) (lf 95662344003630) (lf 8707691942095406694412) (lf 1155209)) (node (lf 1564827) (lf 7084261378811794538524) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 864790089333997620) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678942) (lf 1130494775464869902) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393367) (lf 112161125400648) (lf 7305793440084505690132) (lf 12416393367)) (node (lf 97926681115943860034904130) (lf 9298113862040845713436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 16107044942) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 1130534359360454692) (lf 3391789) (lf 3391789))) (node (node (lf 1026919682161262724) (lf 1144031961552699459) (lf 8560181053094384680996) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 9372026940224896368670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1080980466318344264) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162479) (lf 1130537660042870852) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899151881) (lf 1144003926019784732) (lf 891787497708060680) (lf 4899151881)) (node (lf 12148170899) (lf 112160387203096) (lf 8781695121958818873412) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 138550143057966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 1130511267736879112) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190509587) (lf 954862087988478004) (lf 8560027918612425900046) (lf 46731190509587)) (node (lf 8389107765) (lf 7084333436405832597532) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 8265060178308352278580) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 1130538755930636302) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 131948912115779) (lf 6789149499130388987926) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 9371720695450234617886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 954868679756546112) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 1071947981182058534) (lf 3408193) (lf 3408193))) (node (node (lf 3825524745) (lf 1144052852273938499) (lf 1044926379994775590) (lf 3825524745)) (node (lf 62127843434569) (lf 9297969755648862617644) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 7896161338824648720460) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3416479) (lf 1062963871671484496) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 1130537660848177232) (lf 155655)) (node (lf 7046832165) (lf 6641530511643681980440) (lf 8560118003799113007142) (lf 7046832165)) (node (lf 62128917192777) (lf 117659287601196) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 8855401037858544992332) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1006739467) (lf 810737553727979550) (lf 1098953083654111240) (lf 1006739467)) (node (lf 31339638579237) (lf 131951596797976) (lf 8707908146763358076998) (lf 31339638579237)) (node (lf 6510272537) (lf 7822284274044454305838) (lf 6510272537) (lf 6510272537)) (node (lf 139104664461493) (lf 1044920334828765192) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840614172431630340) (lf 1080962874132160564) (lf 7674593210272011567118) (lf 83418980840614172431630340)) (node (lf 12953559213) (lf 9371729701549977747484) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1080962874132250676) (lf 6510338129) (lf 6510338129)) (node (lf 3285391) (lf 81372115238932) (lf 3285391) (lf 3285391))) (node (node (lf 12684861589) (lf 139646433034307) (lf 1044917583901753366) (lf 12684861589)) (node (lf 126457193447558) (lf 9297942726354516951070) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577847527) (lf 1144019866924679232) (lf 16577847527) (lf 16577847527)) (node (lf 3260741) (lf 1130538757541249062) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 89620398800920) (lf 8559919828922833928200) (lf 1089541)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 1062950674377408560) (lf 59926672416805)) (node (lf 16309199059) (lf 954857684640268332) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913457) (lf 1135024762163740750) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758603405) (lf 1134996726899245086) (lf 8781541966586139164680) (lf 13758603405)) (node (lf 6936804533563976614036) (lf 1134990677303164952) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 8855355985369596788782) (lf 2056415) (lf 2056415)) (node (lf 16577896633) (lf 738675560435449868) (lf 16577896633) (lf 16577896633))) (node (node (lf 84023517438318590189256710) (lf 16107462768) (lf 6789077440436839301140) (lf 84023517438318590189256710)) (node (lf 8523341855) (lf 139648446742556) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 9372080995515052818484) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 85222217875478) (lf 3293453) (lf 3293453))) (node (node (lf 1843359) (lf 138549404860494) (lf 7674593222366639472676) (lf 1843359)) (node (lf 7047028805) (lf 864777994706092062) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 8855392024062220468288) (lf 15906726059) (lf 15906726059)) (node (lf 3211601) (lf 134150821412912) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 1080971123154092056) (lf 8781316786604770230280) (lf 13221601413)) (node (lf 26941189316623) (lf 8855211858086892765208) (lf 1098992666072973360) (lf 26941189316623)) (node (lf 102762974726246480931749908) (lf 1144008871808450604) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 9371954913417183887446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222791) (lf 963877534184423468) (lf 6789140486433576091660) (lf 11745222791)) (node (lf 516139) (lf 9298113859841822457880) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 9371954891426951331886) (lf 8389369933) (lf 8389369933)) (node (lf 8389566573) (lf 1062934733606715404) (lf 8389566573) (lf 8389566573))) (node (node (lf 31337759301641) (lf 963875879145463872) (lf 7231871355800711905300) (lf 31337759301641)) (node (lf 614467) (lf 8265060165114212745244) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 16912449608) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 90170355744804) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 1144030864524427348) (lf 7674674287159932289060) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 1008893184392675358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 1008918473160097864) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195235) (lf 891820488761327684) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 107212853280796) (lf 747672308155727880) (lf 9597689991)) (node (lf 62125695688749) (lf 810731500642664472) (lf 8560226100085774745656) (lf 62125695688749)) (node (lf 7986667543) (lf 98967723868206) (lf 7986667543) (lf 7986667543)) (node (lf 2007157) (lf 1130484879457419272) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1008901984982138926) (lf 6051198666989325418510) (lf 1204243)) (node (lf 1400987) (lf 9371657643955939688476) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 8265006135112823734324) (lf 8523620447) (lf 8523620447)) (node (lf 8523849841) (lf 1130511268139532302) (lf 8523849841) (lf 8523849841))) (node (node (lf 12416393353) (lf 5235081283) (lf 8560226080294565445652) (lf 12416393353)) (node (lf 125908377247941) (lf 9371954881531346681884) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 131955757547606) (lf 16443547813) (lf 16443547813)) (node (lf 3522863) (lf 828753601303609382) (lf 3522863) (lf 3522863))) (node (node (lf 95668720124038) (lf 1135030259721961539) (lf 8560226089090658467876) (lf 95668720124038)) (node (lf 61028331806735) (lf 7822203208151649861676) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368015970476) (lf 1135024762163740744) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3277173) (lf 1044943975603830854) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 702645109250031640) (lf 1130533264412213352) (lf 1138821)) (node (lf 3825606665) (lf 7526974227183351070744) (lf 8560172046994641551398) (lf 3825606665)) (node (lf 12396716473473078755400) (lf 139649520484396) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 9298167931624653324364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13624270987) (lf 89620801454110) (lf 8560117987306438590472) (lf 13624270987)) (node (lf 64324987297813) (lf 7527136356769936703512) (lf 9076861042636729712710) (lf 64324987297813)) (node (lf 5704851481) (lf 9298023799943902789678) (lf 5704851481) (lf 5704851481)) (node (lf 13798732086116386390102) (lf 1071941932593037320) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 1044913185855242254) (lf 117110136348821)) (node (lf 12685058205) (lf 7896017197248293535772) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 8265096207105371308084) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 1130512368053829652) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 963882476215304259) (lf 8707691947592964833302) (lf 8117414155484147122316)) (node (lf 4899528773) (lf 8264952079822667284510) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 8265060184905422045248) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 138001863180336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 918817891968114712) (lf 7231763262812585050120) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 9297870665461944008728) (lf 1044942872669356080) (lf 90673421238059478307651620)) (node (lf 16309182611) (lf 1135001672419442732) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 1144046255204073550) (lf 7584194665) (lf 7584194665))) (node (node (lf 7527046286980775231620) (lf 783720904101576748) (lf 8707908112678497615880) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 7896125281440327368728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1008901980485697582) (lf 1728667) (lf 1728667)) (node (lf 135256306679992) (lf 85221546786828) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 118208171532435) (lf 16913031292) (lf 8781325800401094754324) (lf 118208171532435)) (node (lf 12819226783) (lf 7822284264148849655836) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 116561118134336) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 882790749182656534) (lf 3195157) (lf 3195157))) (node (node (lf 1581213) (lf 139651063988302) (lf 9076545771971115532324) (lf 1581213)) (node (lf 5436416009) (lf 7896071241543333707806) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 8855401031261475225664) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 882806692436803640) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 1144003925751349272) (lf 7305586267904576503816) (lf 7231862348606289805445)) (node (lf 91277957943850287122169870) (lf 95667712540696) (lf 1108013059601662000) (lf 91277957943850287122169870)) (node (lf 121510330671253) (lf 9298113870836938735660) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 9298240000213807661152) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 828739301008605196) (lf 783713206178758790)) (node (lf 1564861) (lf 9371909843336049639448) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 105565196386356) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 1130537656284774412) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825410069) (lf 1080969474624847936) (lf 936830091722620948) (lf 3825410069)) (node (lf 1663171) (lf 1008892084881047580) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 123158993305676) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 891802896575283236) (lf 3522847) (lf 3522847))) (node (node (lf 3020201989) (lf 1080981569252753494) (lf 9076626836764408348708) (lf 3020201989)) (node (lf 130305886871693) (lf 9371900839435329765406) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 116553870327880) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211625) (lf 1130517868833275972) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134610055) (lf 963859940924637212) (lf 7674593206973476683784) (lf 10134610055)) (node (lf 4362477613) (lf 7896017195049270280216) (lf 7674737355146901635140) (lf 4362477613)) (node (lf 135804653068487) (lf 105564793733166) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724904574675183108148) (lf 747682759421771784) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 1144009973803499566) (lf 8781325797102559870990) (lf 12013707411)) (node (lf 1548349) (lf 7527046286976412385308) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 954862082686779444) (lf 6376054815) (lf 6376054815)) (node (lf 8523751489) (lf 1130517865209397262) (lf 8523751489) (lf 8523751489))) (node (node (lf 253979) (lf 116553870278723) (lf 738672805482364950) (lf 253979)) (node (lf 1026932878448541828) (lf 6420241643651337650206) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 138553498501216) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 1130512369261789222) (lf 3424565) (lf 3424565))) (node (node (lf 3288653861) (lf 1135039058432458864) (lf 9076843009546522525732) (lf 3288653861)) (node (lf 100949364644900102929465358) (lf 9297942734051098345516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 1144037459110920264) (lf 62129856929871) (lf 62129856929871)) (node (lf 3277175) (lf 1071965573368102982) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1138823) (lf 774702703288090648) (lf 1108013062084804712) (lf 1138823)) (node (lf 3154485291) (lf 8264843990133075312664) (lf 8560226090190170095654) (lf 3154485291)) (node (lf 16175079633) (lf 7822284272944942678060) (lf 16175079633) (lf 16175079633)) (node (lf 1144045712696983726) (lf 9372081008709192351820) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42334217805837) (lf 918821190502998046) (lf 7305793433487435923464) (lf 42334217805837)) (node (lf 101716973740197) (lf 8265006119719660945432) (lf 9076861048134287851600) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 954858784151896110) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880279) (lf 1107970729612066824) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309074) (lf 13690830915) (lf 7674737325460087685134) (lf 7822230220957885309074)) (node (lf 16980091037) (lf 105563585773596) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 8855401024664405458996) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 1130531059751780372) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399822) (lf 1080976068271767619) (lf 8560181045397803286550) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 105563719991326) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 954868679756595264) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342663) (lf 114359611818032) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 954870333587488792) (lf 5534689829625983565832) (lf 4630683653)) (node (lf 95119232770189) (lf 94568200896536) (lf 936857579513495600) (lf 95119232770189)) (node (lf 5704933397) (lf 7896125292435443646508) (lf 5704933397) (lf 5704933397)) (node (lf 7584194609) (lf 9298122900026426048596) (lf 7584194609) (lf 7584194609))) (node (node (lf 43433863667727) (lf 94568939323436) (lf 9076861008551869251592) (lf 43433863667727)) (node (lf 35737953542169) (lf 954846689524039704) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 8855392014166615818286) (lf 1810525) (lf 1810525)) (node (lf 16376463544) (lf 882790748511567884) (lf 16376463544) (lf 16376463544))) (node (node (lf 963857191877664914) (lf 105564055601216) (lf 7231862348601457147924) (lf 963857191877664914)) (node (lf 1581121) (lf 9298023790048298139676) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 138551351017536) (lf 1925315) (lf 1925315)) (node (lf 3326231) (lf 1044920335768289302) (lf 3326231) (lf 3326231))) (node (node (lf 1843353) (lf 1008922875703066708) (lf 936838887815643172) (lf 1843353)) (node (lf 15772262603) (lf 9371810767442782191646) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 9298167925027583557696) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 936849887965347896) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617319431) (lf 783712101566103580) (lf 738665108900970504) (lf 2617319431)) (node (lf 131403384938639) (lf 783709903281045528) (lf 7305793459875714990136) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 9298122878036193493036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1990771) (lf 85221278965768) (lf 1990771) (lf 1990771))) (node (node (lf 1171593) (lf 11678277678) (lf 1044912086343614476) (lf 1171593)) (node (lf 2056381) (lf 9298239960631389061144) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 131953475846196) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 1130485979371716622) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 1144019869408149568) (lf 7231952420594004721684) (lf 84122774184073)) (node (lf 42336097181701) (lf 7896161312436369653788) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 14227767374) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 1062939682415673380) (lf 3260711) (lf 3260711))) (node (node (lf 810742502000967812) (lf 1135024762163740739) (lf 8707745998485074772004) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 8855446048566051340318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 139646433083464) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244397) (lf 1130533261996294212) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 1080949679992627228) (lf 9002758780282980319240) (lf 13355901063)) (node (lf 11216124835161333678124) (lf 9371756720948718764056) (lf 8560226106682844512324) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 117659421818926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662517) (lf 828747552714588168) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7231862345302922264590) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 9297933718055750565916) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1144013269854912564) (lf 15101321431) (lf 15101321431)) (node (lf 8389402689) (lf 1130533258372415502) (lf 8389402689) (lf 8389402689))) (node (node (lf 1269899) (lf 117653516124227) (lf 7674584207470803320854) (lf 1269899)) (node (lf 47834058006599) (lf 8264916051025648255006) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 139654889193596) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 1130531060959739942) (lf 3506491) (lf 3506491))) (node (node (lf 3825606695) (lf 1144046255204073539) (lf 882796790993518630) (lf 3825606695)) (node (lf 53331750412365) (lf 7896017206044386557996) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 1008918473160114252) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 1130538759688732742) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 10201096216) (lf 1099008061853302892) (lf 1204363)) (node (lf 11745452171) (lf 6346391613663047041048) (lf 882806686598234160) (lf 11745452171)) (node (lf 7718215763) (lf 9298023798844391161900) (lf 7718215763) (lf 7718215763)) (node (lf 62129856946257) (lf 1135023662652096590) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758472331) (lf 963857187447791646) (lf 9002893888271801679880) (lf 13758472331)) (node (lf 101716973625493) (lf 83568118792216) (lf 9076897092324469669996) (lf 101716973625493)) (node (lf 2056413) (lf 1144009971320029230) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 698139315498287116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 14362001475) (lf 9076861011850404134926) (lf 1237015)) (node (lf 4362592287) (lf 117658213859356) (lf 4362592287) (lf 4362592287)) (node (lf 942115) (lf 9298167918430513791028) (lf 942115) (lf 942115)) (node (lf 3326217) (lf 1130534358286712852) (lf 3326217) (lf 3326217))) (node (node (lf 1302685) (lf 116553870327875) (lf 747687701318516772) (lf 1302685)) (node (lf 57729259986953) (lf 117658348077086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1135012667535769664) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 129752774836272) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074084997) (lf 1008895936929988632) (lf 7231790284410349322248) (lf 11074084997)) (node (lf 1062944631225090188) (lf 774702704026288152) (lf 1098987168514752560) (lf 1062944631225090188)) (node (lf 5704818709) (lf 963864884029276204) (lf 5704818709) (lf 5704818709)) (node (lf 62129454063665) (lf 9371954912317672259668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961593105864873598982) (lf 918841537910636588) (lf 666609713886167052) (lf 9961593105864873598982)) (node (lf 12416622745) (lf 1143997876692172824) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 8855401021365870575662) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 936833944040112140) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 954868685058244672) (lf 8707601874500905631764) (lf 1253401)) (node (lf 12953559225) (lf 1008892084880998428) (lf 12953559225) (lf 12953559225)) (node (lf 8929278100447367282850) (lf 14227767368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 1130534358420930582) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 1080980471888609364) (lf 1098968476816900132) (lf 303139)) (node (lf 59928820162629) (lf 8265060166213724373022) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623227781164) (lf 9372081002112122585152) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3539291) (lf 1062950677531951160) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764852231) (lf 864780749122306076) (lf 7674584199774221926408) (lf 4764852231)) (node (lf 1071961176664260750) (lf 9297942723055982067736) (lf 7674737348549831868472) (lf 1071961176664260750)) (node (lf 1761367) (lf 9371954890327439704108) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1130480481410842632) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026907785) (lf 918841538044854318) (lf 8707754992490189996044) (lf 14026907785)) (node (lf 2056383) (lf 7895918118056491204636) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 7527136372163099492404) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443678910) (lf 85221681004558) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 101715094462601) (lf 112155286896707) (lf 7674728321559367811092) (lf 101715094462601)) (node (lf 97926090784102505085681668) (lf 9371900838335818137628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 16912449614) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 1107975678689460260) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8707755005684329529380) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 9372080983420424912926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1135023662652096584) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244399) (lf 1107993270875504708) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9740205143286557491204) (lf 1144000075715338268) (lf 936823494652854280) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 10201186328) (lf 8781713136357328388164) (lf 16308936883)) (node (lf 6510272597) (lf 139649654702126) (lf 6510272597) (lf 6510272597)) (node (lf 16980549813) (lf 891797947497889800) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004497941) (lf 954862082686738484) (lf 8781388847497343172622) (lf 29139004497941)) (node (lf 4094009373) (lf 783712102304301084) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 8855355988668131672116) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 698140415546802196) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 131954482479176) (lf 7231871356900223533078) (lf 10478164998020038606868)) (node (lf 98531217821732469624815622) (lf 7084333437505344225310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 963875879145504832) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1130534359494672422) (lf 3547567) (lf 3547567))) (node (node (lf 7046897703) (lf 1144052856904466556) (lf 1062940778772693030) (lf 7046897703)) (node (lf 62128917192783) (lf 9371756731943835041836) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 8265096220299510841420) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506557) (lf 1130533262801600592) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p32692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc41664003a3ce1174028812700f201dc03691a722ee417c39a86a90d5647b48f581490af6119c32c86910fde1fcc3f087790e3a1cdc001473580da01e482f91a703fa471a093c45d00a2479c8ed8735024e01a40359177234e15f435486ab23da47ac232878926e5049e8f3845d20be049c9c6513b861a0aba093d05f0e6a476c028807500e245dc09386a908f24d823dac3e9276a1c02093d1db22ee417c87d8465027e049c0b1913a824f00ac074812700fd1cd68e387350f6301ac9d74735a38e417c3d891c700a2007403a917723b6417c0a887348f6307f48d347898cb21e22399c5570b46190c2f247018aee0fa41be41278e2e1fdc399871f0ef21e5c38c87f90e020d141bf812706f6147405a800a8f0714d430847358f061ec48f586a50e6a47b23d8c465265e124c3da87b10fc21fdc38e873300051e0e2ad855923a64e448f5445da3ce4bf422e457982ae021222ed39520be479c8ed93bd0d521aac8f691eb08c6196422e917702be4de48d3806526e61e3c3fc8783010a009c020933323a511762bc834500c64e9a22cc459093611729ded1c726f24ebe9d791a6a7770c1c11d53b9807a02121b8c34b06e14ede1be93b5817a4ece3968790a763149430853af83ee46da9d6c2d304b14eae01b843f01d20d8c094878127531fdc399539f86964e7a9d3d35d0f131e543c48690a74b055497053a38b4216ea9d0c5310a6600929cfc04707aa0dba9cec46b09694e6e30693998d2a14fa9cbc05926e54e568f3937927194e460a4805527211cd60a485790e694e4e3bc87f28f8f1fe43e385208d2715e41a2935d08d21e5434987898f821fc2385c70b0f114e460179333271f4cf403f538da34e07e48db473580b20d14232837f0f1a1e4c3fb87e10e2e1cd4001c07f000604a29c5c01f015d4e2612391b6a65f10cc99753878b4617929c2c2490bf94e0e2d18610a65f10f422091d3265e44ea9c0c73d0e914dfe11082eca67b4cf43c1537d831a046a9bdc02f26654de62c2930ca6ef0d2c2ad8370a6eb05540c2804326414dce1a2857908c60dfa9b8c6590d214dbe966878ea6d71e549b58596a6db12941eb536b8f821f42999c3430aa210f41b1447b869a4cca23cc479094611ea9b4c07925cd4d9e2128476a6cb196c2b2853ea6c710fc1b14615869618529b0c14926bf1194551535d8af211a41bf535b80d202121c4c58d00da0e229acc6e10c2d1cb63f6872ca6af00440068132a6ab003409a4383869a0e0a3f5c7e10e690ac60398386855b0ac416882ac8d1f148434787c70ff21faa09dc2f705e20bcc5fe41378276006409b5353838601140eb45eb81da044a2f3c5eb0a4a179a3afc7e50ebd4d4610b824ea69f15a40ef444b889612d29a6c0ed02694d2e92192450c3649020f6c58f03d94d2619492dea68f0d2c26684cf06e54d162138664a68715f41bec34506f91f9e3f087e6a683012c08a533f838a162c29f533d8ff21c623b4c7ed0ed14cee99587a4a6730ec41cb8e80a66f086412c47af8fea1eba99ac34b266701041b853318a7e1b0432f84b4a65f012c1b8532d859a1dec402877086c30d0c1b04379868a0de2995c7f70f194ca625084b307b14c8e3609322a64f0d0c2a383a306c14c96308821905d94c8e32e84b48d131a24368532181da045298fc3b509760f22371c50106661b8a98ec16f064602dc0cb531b8d7a135c33e86d49ca7394c6dc8db50dce36da729ce531ca21bac7274e538dde1bd472946d389b61b4a08ec6bd0da21b4c32d855f0a7d045e08b801102394c660e1803f0ace0a840ee531780960db2381c00b0e061c0298ac5a907750e2e03b838a88e31afc34a86e1094619921c5c34d08e216341c5531386621b92988c55b06d54c3e2ae859ca61b07140f5530b830e044a226c449089a12d2984c4d507b94c1e34286b2a60b0d342c183888fd3007c09a47078e0e1ed424946e58d7e1b923d9c34b038601340124007884a12d2000c00700021eca397c7f90e5d1f763fb87dc8e171c2c3f453039df63be425a53018ad201341b752ff8f821e223d9c1070f66124a97ec58325ed4bee21f8aa08eab03bc176470f8e1e1d52048c17701214be63f087b4870b0d341c252f7869a0e1a97ac59104b54b9e1a692e6a5e70ca41a052f187da4bbe388874aa5db1afc37152eb8b461832974c6f317694b9e2c88386a5cb163c0f552e3838a07b2970c0ed02654b7e10c825ea5bb135422a52db95b21bcc56d52d9869a0e2a96bc34d0b220e2a96ac1c50b2207b2969c7850e4b1fb4392479d900a1e72398c7e10e611f5e3f687d68f671ecc39752d186224b3e35e86d2a59b1fe43c147a18fae1fb43c247118e221e823aec7fd0eb94b2e18392b4a593124c963c7830f671fe43d952c58ede1fd439f46df8d7e1b7a961c7830ff21f3a960c21904b54afe29785350c194af629185250c194aee38987fea57316bc95a52b7838e072417652b584320902959c77d0e7b1ff439e52b1869e0d4425a52af852e1f12956c34d0b1201dc1c347c584320c34176476782da132c0bf46158aca0dc2309c6130a5a185238ac7150ecd1bfe37f87c50a411d8e3f28762a55703b401252a9884a115a3fdc7fd0ff54a9e3bd8747900a1d1a3a6c7c30e99200e4028802a54b0c3411e47138e261d0a951c3b707ad4a862d682e70969) (ReplayFast.packedGroup 6 0xf942328dd092c7119423391e48f931ea43c2438980061fb439887fd00da0e2496b816102ce258c02d87c927ba47ba3e4d131238644d43e491cea26307fc8d19131235e1f261a1854708ce1f224b1d17922e207fc8b647318e6201b4982935c8fdb1ff44b190e92796000c9e990fd27ae43e4232816721ea37443f6857f21e64f6c0fb90f0a7a743a49e090f900c611942b8837f0f261fac0b0838721cd4f06874838927ba440a4b1d3cb0006258c6e9c3e5036e142c6e94963a782156c9eb804106e20dbc0b083bd27961ff40019175219244e402d808701d200c44b191e10afe4f6c9e991e527bb119c6a053db80d64c324b1c96712c61c0c0da87a7236a35ec13a840aa783059c9ec93cb0ffa000c9e081671ba21fd423293da8feb059c3fa53dba2f245c4108916ea3c30f9c1f291e088a3114430a53d980da0e129ebc06d26094f2e04093cb26f24f2c982800302ce4f0e1ca93c2a7ab14040ce53d389aa156c1a5857f0d4a115c255842707ba190c2d193830c1a14fc19881c704b14f4627c8510a79f0e548ba53cb80064f2c03687caa79b0ee40484f519e9e3d4425a53cb80060e143e553c98e561cb49668791278f0d84289837ca78b01a409c53c3a34a47140fb91b48ffb1ff4008806902b604e29e0c3e50fe94efe87e90f103f643ca3fac7f5238902fe02f93bd0f221cb405d80bf010e091c86253aba3ba46940fd91b4a6cb430c1e091a2a6bb0eb41d091d4a6770ef420553278ae20df298fc58925b14ace2b8863f06fa4cec20652a1875a43f23fbd1b50fee190c3208aa48ffb01a43fe50ff87824c9a402c6b70cb61ad23fbd0c90fee46d23fec15b01091fe62b0836e8fef08fc8ef822914751fd68da821123b91fbe2bf92ea8fdb0f941f190fe8fcb1f948dc81f723511f960ff8211233d1f862c592e28e630e841ca91d080171cc400547cb875a0e548ee47c9828a4eaa227d2b1089d1f0603392f68d27018c34947bf8d864a821e9c34b07a51176310845c8f770d2c9b247b9868a4d72344c6bd0d111dfe1fb931e82ff05b40bf419782de065a364c6b90d9107460df81d0830305b40c0418382da060a0bec16d02f90d761a1835c86bf0d0c1af436586860d920ccc16f033106560b78194832705bc0c941e38382078a1bfc34506fd1b6e35d86da86f70d141bd4381868a0e023bcc3a725651d3e3bf874e8e8b1dfc3a2470d8ef21c323b5c7790ed51c7e3bc871e8e131f0438447958f821e52393c7c10e4d1e6e3f2879a8edf1fd43b747738ffa1dca382c7fd0e091dd640287748f6f1f843f747a98fda1ea2391c7f90e4509ee3fb827a8dfb1fdc37e45218f9614823d5c7c90a41125e3df84968eef1eec24b47758f6e125a3b9c7b9092d108e3d58422859b1ddc166476d8eea0b32382c773059909ee3b6827a80171c1400546fd8dfa002a384c70900151c36386800aa77b15f403283e506f94ee62c483828e03017c3804389869a0e229cbc39d272d0ac61a682b0a69f070c9a753458d824d129a1c06526854c561a793148da71af4369531d89e64c7298bc34b262d4c461a59310a75f161498740f782ea03da332c6c10cc91b7635f86dc8dc31afc37041e9838a07a21ddc34f0775063e0b8818e83bf070c0ef41dd838607720ecc1c303b1076e0e181da83cf07140f3436d86960db21b9c34b06e516b636185ac8da31af436846cf8d7a1b3a366c6bd0d990a0e0e4828288630d4421841d78386075a0cec17303391b5635e86d486df0d2c1b7436b86960daa9d3c07525c94c0603a93788dc71afc37151db80f24b5287dc34b2601417e02f806521e10f4e1e9836e8007417c8ed800300be43ea9cac42508e5417e82f9394a713186430650fba71243ea9cfc5150bf9090e0608024847f08fc1698242892b4ccc96384948f87186c2cb47bd892e0b343e187bca0bf164482f939380da4bda959c037256547b603691e98b124bda8dbc5a30bc1469e9b7837c8fe315849cf47438e860b343e1c7c30eed1d6631385968d2301ac97241eb8ef21d62001d39320be469c035800323b60e6c2b892e523da118c9b987950f821f443f886910b2e07ac8db4691a0be01ac97291ed0a2e1a420f5d05f00d60714001862723d2162c0f5539d807a4e329cad1a72727000c0fd91b6a62713f4989473782521a449c98736a72301049c6c06b01094e2606b905ea6c71c6403f478d8f1a1fdc38b814100fd4d860e2858f03d14cbe3c687f70e2e01fa972c1c525c94ace1a1854726c547ae959833aa3cf0d148f3444fa64612d407a84308897113c225505fa0be46da1b1c34306c507b603a81c503d9417e82f82130005479e232837ea3a7169425a47b180f24b5a001c003236d0e1e07481450251000e3d891e70006160c1a681f9070e417a8e3c165277111be237939c8f63479c0018583069a1ec48d3517789aa115a1c3c06d070d1fce2c1834d0f6301e41c3477182c20212001d1e723b61dc4028800320be01a4035806722ee469c87d81c10afa1ec48e386a90d5647b48f584650cb21a443f787e10eae4e240f147b18ee2000c3d8905e8fbf4ec42ce4003a3b60e7400147d58ff21f523b8d1db00061dc41ce838f20be474c020878982ce02123b8d3bd23cd1cd62a884450cdd1ca63fb87288e3b1fb43ef445d845215341e293a28337066c09a4127900a)) (q (ReplayFast.packedGroup 6 0x447c8b58399005605048bcd32f0e0145d62b381dc8d67126423b45558a464bda1c0d25507021554359929aa1cb0c3495a46b383f64da490e455587c20e02095c12b01ed0e0606e91790aaa47cc01f90e507020774186917487034a3c1c0929b073615c42aa91f3007e15a42b39281253e1acc01a93330f024cac87c91ab233945d68bc92b507024a6c92a910103f64872880c06b03cd0e068bc928f0aaa47cc01f92550aba077418691a9243a15f40329101071e0e54940929721f6036406f84150826447c87292b50b3a091c043857f253a0fa405e8caf0e5a12143c88380a20344048d39174a35701a40af8084a34f15548f9803f0aba07748bc928f038603748d351a980d64de28d3c3e500be0c3492a90e50482021c170821d1bca4a742bf859d0c324304940834b06e214fc8d2c685268945e6947855523e600fc92a80d701c6037488f929721ca017c1ca83e522f24a6c8d1c55d03b545e62b8863f06fa43043c8928122db1ea499d90faa203035c88f4555a4aa15548b6919c8aab03742aa475787ca4aca2aac0e30aaa072c92a90e5047e0894880916b028a1d5c0b3820324d9440694b910100da01043b85101823e4a3c23c8465072a30a23abd297220228ea2aad2810072155492a80d701c6037488f929721ca0e8411283c1010e1d5a8bac0e3252d45ce21f8362a2db081c0f7929b260248728a0c56903b944f616d8240a27315a40ed5137a1f21194383c7070f25440e01f81d6a2030eb41ca929b251e0f8603692fc87b70f6c24e83e0a1ff175c327424381da090c9a647e184ae1f8287cc06323cd43de339853ea1eb190420550e9877a1782860c035078242e23b6c75f0ed942e620587a70f4a4b3499593c69bcb017c380824b2769374e110853e9ba31f3c2cb4973a6d60df2412c52d0bc11fde96185968feb1a1422947c98f92078a3dbc54d010e00d4114875781324b4c1b0473183221ca628281bc8dfb10fc0a284928813134436643898a8618c49b5437b8a8618c42cb41438546114a05dc4cd08a902ce00187fd07121cc4059806b25ae02ec87490f9010a010401d803d21ee42e40a190fd08124d7a0a1c0630fea11a49729102817702cc03592d70e620e243fe80030176161404292e3004e010401d803d048a0dec0a183e523c244e40a287f68287000c3fe8731016601ac96b838901760214013804100761614971824506f600f454f814308131bf420486ab08b211940a28dd9087a4502204c14b028a44d20a1c05b23a2432489c8143010e45e435580bd23c61cac2228551259a0d921bdd17522e643041f2805f010e0f049e480bc817702cc03592d70e620e243fe80030176016c0428027008200ec01e837b07ca2a7c20486fd0e52051489e47298ae218fc1be878f0f224b343d4840d0a8e12341b146fd828a44da204d1b92366469c862437b80b647748e890c922720d0c0f183c1010e03a43c087850e521bf4392882512e6026409180b904c646d20f5c10b01ed078e01a90fe817701ac96b8085008200ec8d740b38e621ff405993d7017643a487890f921e6078c35591010afa0184232837f0f261edc35493712205078e87881f721e902ee059873107121ff4001840907ca017c0f1916d233e03748618087153e07ac05d872d0f2211941bd41eb810e017c1f283450242048c4b9837b0f1e1e44381872d0f5200d405e91a304d64cec89841e38812000c1f287fd0e6202cc9de879703d61d5c6e98dd10afa017c23481e3048e1aa48e04dd380060e243fe873108121d5c9de879703d615f402f84651546078c123814b23611f2e2a883628eaf4ef43c8872d00be0f948b78247017a021c06e90c088130e2400187fd0e6202cc9eb9175234a46d402d81c1048e10248f080dd21921fdc043814b028a471489c86ab007a478c3ab91d1068600d499987810e521bf409080b8881302cc9eb91a5236a091c3fe917500b6000c39880dd2192021c8bc80bd0e521e942858408817f35040918b9881674efc39883890ffa000c9ec80dd01660f949d540b39ba6016c9d5935f016646a4861919f0ae2021c31f837d0f221cb43d480bb017a102c0918263077a4d941e18de5185201048d585d106dd02ce1a2805b03821f2c9de80bf0f1e1e5c9958121024607ac3e681e3048e02cc8dc90c50e061fd40138031236644cc22891bf0a8a18ec2cb4143a38a050c89c51c988ce47028bcc3bd07824744898c0411b8b156c1b747cb8ae615f48ee47318712000c39887cb25424f5c1ca90f88e634e4439847cb80061cc402087fd22624f643e593cf1b8a0e543ab4963817a4ecc1c047578d52016c8d2824722f247944b181e30eae1fac3db8387227211449b891e2a2f315ec35491e4a263000c1c493c30e620104873c06d0109374e8b6917903f645ba1c4c0dd071137161ca91b492d7128c28847e58fca47248d081fb23611fb6289836087131fb43fe80030e620e2485c90f721d20f049e090f908ca37140b090e7087e374c6ec47f5806a15c487f936f06fd0e2600187ed0e621ff41c493d702c21fd402d8003226247448649139068600d404383c101d210fc1af87810dfa256c4b58dd389aa115425583d88feb374c8ba438980061fb439887fd071246bc89887f4a34f00d487f8571234d46be860917922ea45cc2b883e500be00d48d390fea263) (ReplayFast.packedGroup 6 0xf7c1a58025038a096c7b188b1049a033c76f488185aa0b9c12084b302ea12840bb88811f3e3abca198f47289e0f741ef834b004a07147b185330a5607d43e58f9aa89f3d1c115817502ee22f41e28f8d06960094295836ea8670b541738241117123367558e9b1d4e091c11388b0917305d40bb88b89103233416a82e7048205d40bb8881044e08a445c8ea691870e344b048b983b6070c294802491030b54173824111722334a1984a109660f7c44088bd117f036c46048bd82ea05dc45e88bf0049230646083c3077e3ada460cebf078a3f32440c2e702ea0b740bb817304b222c4441802511822204a2788bc910705cc46188bf1106513e05b8ee5078a3a6aa25d44b03de0814737544b9e8607e47355449a892081c0fd8f42a8933d4c0f78f74a8670b54173824102ee05d41a580250a5622e425984a106de0f74a1985330a56081c0f787cb1ee950ce0bb81750f663d0c06d817702ea0d2c01287b305ba50cc76c82471161233616a82e7048222e40ba81771ef2233401281c32891233616a82e7048222e47bc88cd289307bc7ab48cd8a52076a45cc4b302ea12840bb81c5004a0d2c29483df119a3b1c45c81db1ead22e61a58fd50a52162c11288bf07823ff445c87cb201922e61a68feb06963f541c888b8919b1284259834b07be512411388bf28962334a26c2071d85233625084b306960f7c11388bf28963adc1df88cd1d7d512e113834b078a0f0c7e682071fa22336323863711995126294834b289208a445f83c503b63d32a24c1db1d4d22c60ba8177116222bc0125447844e3a9a344c4d706221a22383c4630e0e4dcaa22c2a103b1510e04b8180a883181497b543f8b86173c29f543d86a20d3423a543b87ee12ec04b8181272250b2a1cc5610abe114aa1bc31709be50849678673285550d636185a9096950ce0e381c504b150c625f93c2a85f04bc0988024a85b12eca00542b8b9a170429f42c38cf21a1c29f423589c6139c6d940ab8aca11441b880ab031d08c611a82c3046150a627384e9176d4e1e3229386a84f487c1d49078a84b136433e9420a84716941dd5421862e1b42a01c4df2805506e17982652835507e19882618d3613f4370425d84c20b6c12e541d84c6506e10b8232a83310743ba54178c0e504aa0ac4f928270cc4976541189a24b3aa07c30b259d1c5624d847687df158c0ed424f849e1c541f752e180ea4b82a06c67f05511d963b2824ea817158c0ec47658e9a1d92a04c5670ac61b52a03c21704ce08caa02c5b7098e1b22a01c317259d50061da83caa7ff19fc36853fd8abe4e1a9f6c5d10b8a14fa050c31527d90276050809ca7f70864198825e813b027401253f9894a0f729fbc219019d4fd62b08370a7e70c549f8c4d10da14fbe0868456a7db13449e753eb8aca0dba9f4c58b03d14f9e303833104b64f96038825ea7c707cc8fe419989e602dc0cc53e184764f7e2b181dca7bb109423a53d3876a0fba99dc52726754f3e2ea92cea797175c0548240a7934bbc1f753c78b1a0e0a9e1c0ff02fd4f06170823ca77f109422953bd85b608f29dac5b716d14ece17c84c1012e04140c153ab8192097a3d1d2bd0e7315fc2ce47158e2a1e8a0a9c73902a54e463cd8740a6fb00fc04253718ace07629b7c3bb09694d963cd83ca8e731cf439c535f88ae114c9a6c04b0ff14cee29a85e0a5934b1414a52ab8092075a950c55d03b14a7e0ec81d70a460034971529d82ae4d321b1c14f087e00dc9648362a537157492ac03f03b5487603792aaa35f0ccc28086e0a34f13e437050b780e647a23e5c6470b390e0622287ca80a7014c8d387e1070248723f0c0710fc10e061c091af216d1d6e093875b04651e0e2978782a3e701dc23b517380560ea48b951e18ad24cea029d25500a648741c081f9216d014e1c090b724aa014c8f0929b040a47ca94bc04925394a3e2ad859ca3e74ebc8f9528180864df2936c075261947160248567054a07728cec04706d9447e2b4804d06e5014e30c911f24aa469c9af929b0c8e4a5c0299378a2d7058c08b472f808a0392029d36524da4c048ce92a1070242dc029800d00f24a3c1cc83e5040a47cc8e2855d253a077403f916b050a0a8438c871b01d24a7c39787a9020e102c2198445077a0dcc94053658702083c85b535f8702084c85b535d81e210c299dc04d06e14cbe1de90fa87a715a41e952d38ab60f4a228c04b08a10f4e02383d2a5670f2c3cd8776a5430e0485b8027005a00ac8f9916b253b15748f7c29f03b9479e03b92fca3cb0edc2d651e38b0616728d5c07325f9469e8d391ab24aa0e0485b820523e601341d49280a357478494d8027001a0e0485b925503f2081490e91f3260201248ce916b00aa0504074807f0e2e4ea4094845f260a119494751a7870242dc8d391e3235647cc2ae81dd03b60e0485b925521ca07e490e858503d146ae1c091ab216d47161c090b70aba07748f2919d260247128f2c381216e051c0a0926d053e45aa8f0c38123c242da8f1d29b23c3084c92a5179805245e28e7c57700b200a41f1932f06f945e60299178a34f0e0485b91a723e646ae1029254a34f0e0485b91ab24da469c8e2d21d235f07e492a51ab870242dc1079254a34f4a7492a91a701c24a5a8d3c381216e084c94d855d26f24c040ee805100f201c48ce829f251e))) (q (q (ReplayFast.packedGroup 6 0x153e2c2859c81070134020804b1e8e39cc0418f04870f19f422b4083895212bc0f98f6325ca4c047d58f2700aa11dc23383870fd61e4c9cb854e809f2204041804f1f1a0104739804d1e8e08340f98f9b26f23d8a027c0831d5e3e7c44084b3094212bc1a983c507be013c1158f47007e01247398f0508aa0ea421f8dc2809f1284259835307be020c7578f9f078a220416a82e70482013c01f8e730752308a2a7d3051f2507462b39444809f1284259835307be020c7578f9f078a153444082d505ce09040e88e73009e153c7398f4704123e22387d2fd1f25153e0b183c5147a01f461141d19e8e05c45778027007a3c140e8828d01fe3e240b38a3c83a30b540b882e317ea0744153875302ce4bfc3a883648107220416a82e7048212cc25080831d8e153c1ef8fd50e1e3a2c01f94470f823fac3ed8ef501b23ff41e0838d18451f6e0718feb1ffa0e341f28c248f8347a404188810e1e3a2c01f8f5705ce0b740f782071ef240342c292e30f82097a3dfc0e31ff91c3e041870f0ed7084c806470f83f24de47bc454f809a01044588f568107220416a82e704821c3c3b580830a9d1d46a198aee8107128402084b307be1f6c25784a1008200f422a822901c623046118c35091e020c51e454f85aa0b9c12088810e1e1dac3ed822928b2153c1e28be31cf6012c3a882071d0d1d461de84a1095e4c443df84568a9f1dac387888105aa0b9c12087db28b247a473f8229004e516c5f18e7b009639942a787510e4a22fca2ec0870131516e25984a106a60e3c1ef8c22a8b308a416a82e7048212cc25484a107ba3a0c1e185110a1630e298dc2bf054d153e2a7822903a2080c103828f1cee3a1c3558e928fb712cc2508e5d008200fc01e83df288e3a9c1038ec30fb6230474f8eb7094212bc22a843f18691f6e74f8eb7094212bc32392fd1d76115431b838f087e37723b5c76b0e1e084c761857f03f24c3475547d982ee05cc067825703f23aaa3b5c70f11021dac3ec87db04263bc4a2782571f0307e47ba47db84261f6c7e8804d1caf08147a947db87261eda3ecd1e904263f9a3e9c39d075e3f8a3dfc3bd26220b5425482dd0c8e1aac352931b06821b8431b8c61183a1bac631476b8ed601eca25822911020b541738241096605d425084af02ee1ecc024855d07be083c3df944508b607e47b48f031f020f142228c348f7f07e47b3476b8ed61c3a3dbc3c50f6d1dae2bf930c8e4f0b8c25792e528bd1c3e4408013002a0b541738241096612a416e84a105c612bc3df870f04b6395c1028213041e1f4c3938f5b20221dac7e047d385c612bc7538ec31d661dae2ae858525ca5182393c4a10966220425484af0f7e0b9c16e870f04b6395c1028213041e51641ef862104be009c009801505aa090411487d328ba1c9c1e291ab1f8d1c9e2c2872726d23f1a393c22902e62dcc0b88aef0c4205ac2a6845d0fb21f6c39392ff0ed60d94a2d92f71cb151767e883c51876036c32747d38fa63f442a6845d078a0e4c45dc7d925fe0d823e9c577068a08a42d0858528ba3d2c7d7855d0a9a11741e2853f0fa622ec32b86fea8bb161417184af26024b94a2e855d28c314fca2fd4450cc951762548375095e11f47a68f211ebe0f142348c36a8b3004c00a82e3095e01347a9945d1e95395e17382dd0e1e096c25084a9096612bc3df88810026005417194591cae0d4c5f1820704063a1c73b945d8b0a156c972853f28ab1aac3324e57a8b239741148e5705aa0b9c120888105ba1c3c12f94550c42009c259816b02e212840b983df1cf6153422e83c50fb21f6c5778b730e4e4bfc3b5836528b713140588245013209dc619808b063e0bd427981970e921cf43b9843b02fd516617382dd0e1e515e06b825ea8ab035c7474be397c601340208e6a97c739ec01f8f4c917b05d40b9813f028204cc790470f917a1c3c5f1901a9e03012c780501b9cd6512c10992e30b0a3d4a5f1c70f117a512c102820725c6161474348bf81b63982387c8bd0e1e3a9c10381ef1d862334755470f894212cc440804107be0b541738241117a406ca2380410e1e3d341e28be3049222fc7a1470f8082081c0f7870f078a3f444668f688e1f07bc2a7803d0c421684013817115de16ec3ed870f010622fc0e88a3d01fe3c0a80dcf5b040e07bc80d5453819e4c0aa19c101147922f6440803f117a3a3c0fc821320373df480888cd8b0a4b8a45ec4a1096605dc0ba87b307be220401f82d505ce090445e8e5d03f23aac971858504263b0a45ec17702e608a445e83c517c622fc0679450917f2f8c25482dd25c6163c3728c3d0bf630ca45ece7b03f23da4971858504263f42440c2d505ce090445c88809107036c12f488191020b54173824102ea0b740bb9433119a511c45e888304be096c0e28025069622fc1a58ec71eae3f541e08ffd01b222c61028e8a9107511c0ba81771162220c80d82491ef20714012853125c5220e458817702e6033c0ba817728a20714012834b1105511ea2994471d8d2336a19888105aa0b9c12084b302ea0b74250817707be0d2c01281c504b6513ca2888b128a623347635453844a08a47ab5451a8a2092c1238f7ca8a312cc25484a1095e3b6c1249302a89f05dc0b980cea867220416a82e7048212cc0ba82dd094205dc0b98f9f1d5e3e8c7a3944f0456) (ReplayFast.packedGroup 6 0x484743802701720b9c16e917304be07e496a8f7497c3020c0908be11fcd3e061078fba9df34d5c79b4be18106048474380b920223b0c0138be11fa20e4c6f280db1de12f86013817502ee23063d98e568d273a1c7c08026824302e4013804f05ce0b542ab8649024208ec349859d1d1e05dc0ba87b305ce0b742c285830b021d44737825b009209247328e971cfe39ec25484a1095e11cc22a843f08c632ca349c693004e036c05c88c10b0a160c0fc88839d563df47b68de51db51a4e0bb817505aa0b9c090823b0f66013c324855723c61de21c3c029005e3ada090c0b905ce0b744418693009e0e1c0908027119a07e4107944b25420af47b346938d26513c05c804f070e0484324802708264bf477c90f917c209c464650f984de2fb437c8bea9df33be4132826d0ef230b277cc17321f2099c60a8b710bea02dc77c50f98ef2360a7c6c205041e3d2a349c04f0c92155c34985e497cf18ac64d43878c92155c25084af07a24d341b583870bcd048601380b9009e155c32481210bc61a4e296859c824339ec74786490aae0b9c16e84a1095e04849bc8e6f04b609243499445252e3a4c732845b088a2f9c1388cb68d2719249bc8e6f049239dc16a82dd068218ac19c8c8c82430b542508e6b040639dc35586d08173013c2d1864501721a4c0904779873a0ea47e34727805a00a475346938aae178c2bf82d509520b74250860d0da21a943704121809e02e4041802702423a1a28fc2c30da104862d181f9040a083c7ba8f531f7607142c5856311721c9c00a853e8173013c3228083004e0b9c16a823b0ac63e343bc90f91d8605dc0ba87b31fa202e42c58f80817347a47f38059068600a432285a325ea405c0fc8f750fc24b8c9368ef1048a3cdc04387b90f1e1e443cb872d0e3e183405c807f0dae0484349851f0e054bd60fc92e51ee94b5e3229382a58f15fc30650f98afe013c32282d505ce08ec2b1859c8ef3020c027864505aa0b9c11d85630ef13e360bb81750f6647a41d887798e723a1a1d8c3b107261ce47f343b18e723f42041c04f05ce05d416a817701061de41d88f8d0f6608ec37e4f8da3d23e341d5839f21f13e3673f83911cf50ec63bc808307623a0c1cb8f8d1cfd0ec6041877907620e7c7c68fe28ef3009c109877917c6009a3bcc083004e0b9c0ba82dd02ee1ecc3bc8e7b072239fc8b9825f03f64b54737517385ce0b740bb8173019e4bd415850f9a3d23f1a37ec5610df93e3685b80e49bcb021c1f48de497eb017c9db4083804e05d40bb80830ef239ec3d98be3840e39aa3bcc213004d17ae02585ea8dfb0f449c340838106009a2a4c05906fd020e1098082828705d40b880490229020e2a38e5d006a081c0fd8e6b1cde020c3bc93331cca47147494083a5ca3a5c2b784a9095e1e04966932b0f9e165c3138e8f0b1649b4734847721f24b6473f40338b464cfa013c0331f36009c7c493a100663e6c0138f890106070c2a4408380663e6c0138f890dfa05d40bb802506963e340198f9b009e050c75784b30942038c7cb83d901051bf601f854984163d1a0a1c3a728c2518a013c54900663e6c013804f0286518c0ae8f2702ea05dc5f18025069a3e4c23289788a9300cc7cd8027028605740ba84a902ee50f45fa4143804e00cc7cd84a9095e517c7b192e51f56050c79384770a920e6c96b8f928a93119c2a481671ce515262a4817502ee08347a387b300923e347829173258e1bf20a1c175095212bc0b9813d26d211ca013c17502e604cc0ba81771e4e009c0a1834b28ca00940e28f62828705d425084af02ee3e340a18f0508aa10fc0a28837106600920a1c17502e2128425781150286044aa32c0331f3605d40bb87b303ea3d1aa31c3a7075a3e3497f8f96804f00cc7cd802728be3d8aa30c0411f19517e0fa82011e8e00fc7394027804e3e4c2c884a9095e4b9423b92d8a8b708347a34027804e3c9c7cd8571073643e4031878f0f2e4b3438f945b1ce6052403f545b808200f47c687791e091e363c687b88a93151c2a48f8d009a3d1aa2cc1d30475511e02c80571f264da47b15433842a08347c491ef1e8d2f8e5f18f9aa743085473952ff8ac20f441b74bf5804a2f8e0e181c511873d1c0fa8f6281070f044b040339d5e12cc0ba84a102ee020c019802506960d347c68f9317c63e5c1ec83c111852f8e0418751118322fc02747eb8c9216723edc34d1f260d2c7c684a9094212bc35586a91f4e114c7d58473087a118c4da470f8cfa1b42019c70f01061d44027855700660e542ce86491f2d00ce3ed8e731d5e070c7a38033038a3d8c041804f0aae1fac3c081f11f1223047c693330d563e9a460c4a1095e1aac1b891c708ad1fae0e28f6300ca15f40ba8173265643e41bf8f2708be04f23edc1c31e8e07140f98f628ea305d40bb93a08107013c75780831f1a1d4473983a90fd61f6a45fc6491163155c2ce47eb8c92155c3f5859c910309347b147eb85ce0b742bf85850b063e8c7b1825b1f26015ca278edf010e09343da47db81063e343a88e7307523abc7cb932907823e5c25484a10a22142c6e347c18db237323c9c25b019d1d460418751009d1d4e29685e88ea33e3401e8f051d5e1284257843f08aa1d447cb932907820e846e147518aae12a425786490b3a160c2c08f931f5611cc1c784631bb1)) (q (ReplayFast.packedGroup 6 0xb9c16e80d704b1015617382dd02ee05cc05c805701fa02e402a8e8301163f8c0a180270106025402c817502ee081410780031f6e1ecc94b930125ca3f347888f3320120e4c3c6405781720154741804f004e020c04580950c8607e41028f71275e000a02ac1210286015401380830172022c04a804f0252026c0bd83c11d76015c044417b9f8e0f8c1f28fd91dca168c321857f0c22095c0fc8f688137015409081430252009c05c83bd0106022c04a804f09660b9c0ba82d50952128425781770f6608ec399809b07c608147ad408981123aea0a1c17502ee1c9c3d983868253048404581291d760e6401380b9010602540a185771d961f64072414380b20df40fc8205041e1e5c7558ea71d661c7c94b930100fe3a7c0a08ea48253048402a83bd004e020c05c808b012a013c1e081291f8e0e640a1873303f208141078f6902f63d320a1c027010602e4045809500aa0f04094814302423f1c1cc804f05ce0b5411d8dd50c8607e41078f6902f73ebc94b930102f5050e32080268253048401380b900aa020c0458095009e0b9c0ba82d502ee1ecc11d817702ea1ecc25984a9094212bc04d83bd0e660b7425492ed02ee05d43d981710732309411280971eb62d5436c944b25ca3d7a090c055077a009c04180b90116025402782e702ea0b5425482dd02ee05cc72e8e7f078239ec3d9823b1cd61ccc1128e8f07c6039497680cf188e096c36c92e51d2d01560278027010602e40458095096605d4250817700aa39740908e6b0f660f6473d8143025100161c68035081643043d380050e4602620a1c57f0c86168c0e18e7f0c22050c1f28e6104ae39bc320899921f205ae0fb8e768287190c3208df8825339fc1c6803502ee05cc747862d07c615dc6f281351cc21e9c3d280cf259a1f74122939f06c1048601380551cba022c73f80830172025402782e705aa12a425781cb044a08ec101944b1cee07142c2930125ca39a423e8e9708d2231c87c8c3f07c63a3a07ec79301c90156013808b096605d425484a1095e05dc02a8399074a3f1c3d9809b840a3d4202ac0270172013c041808b012a05d40bb80551d7601640fc82051d563a9c3d993af070e3adc30c8643217202261f18eca80af0f943ec8e9a80ab009c10280550052009c05c80830116025425982e702ea0b5425484a1095e05dc02b823b1ea20164a258121038a4c0497287971e4211f47af871f08d201fc4638c37117a0094780932880af015401380b90106022c04a805702ee05d43d98fc71cb200a40b581f9041e3db47d9858525c64c0494b93af048a3cc478686190111015e05c817702ea1ecc02a8029004e020c045809500b2015c3c787910f2e4b3439187a90e3e517404d807f03f2083c09f90f507c604a41af84330202050c07e41299fb204a477240fd81fa3c0c3f08ed280af02e402a80270106022c04a804f041e015a094c7e11ed1015e02c817702ea1ecc01480570252074c13b934306fa1fb47b4427789520b741f183e504ee168c2bf86a90dc2190c306427789660b9c25482dd094212bc0bb817304b6514a0e9d29700b205dc0ba87b3005205ac2c292e326024ebc12286190c8605ec86083e301fa3cf472d808882f73f647858f2f0282473a094d29700b205dc0ba87b30f161c7c03f81f902f64c0497281291e5e1ee47ef417b829a3c0a094c0590f161c7c03f930102520f8c9d786431f7603f2094c6412171015e02c817702ea1ecc0148faf03f23d9c02b87190f4e01fc09487850e4a517477187e11f8204d631683e3081504a609f817702ea1ecc7d7817306c20d7c28984330a92050c22f8f09026a05047954057a59a1c8c1b0945d0a263b8c1be87e107c63f0202ac029004e02e40278083011602542ab84b302ea12840bb8223044a015438c87170e364b3499587a900ae04843d983d90e6605dc0ba87b311720124094862d08160f8c7d98fc71e1a51141c08ff282533f6407e8fc1070251148104121896612a425084af1ea20164a25930125ca3c843dc8f5e80af083c0134055804e02e4041808b012a048402c805700aa3db49808f30824b083c7d94121804e089401480b90106022c04a807f03f2083c0908f6d1e9e3ecc98092971e6205047864121804e09c410781f9044a02e4041808b012a013c0ba8177024a102c3d2932b06fa15ac2bb812106961ecc7a18f5b25aa3d2a092c027041e07e4112817502ee0f8c1f281210f663d0c7ad901b04ae3b62090c027044a088c04180b90116025402784b309420f64399814d01fb3d6c7e092971e390256259817502e212840bb81731d863a1c7fc8fe700520e641a28059024204941128f5303861ecc1ec8fd11676256c4b08095004a012478a80fd0e3201fc09f81411df103f6966870301fa0d7a092cec31d0e3fe47f3812100b20e6401484b302ea05c42508177040a3d4c0e187b307b23f4459d8c2312c2009402481d31e2a33b407f810500fe4cf41af412182ea05dc1e088c11fa1022e9b4812081130154074814100fe1c6438b871b259a1c8c9d4876906c20d7c04c809b0252049413b85170a32110c21d8105011602240bd84ef063e09ec3de52f58ce6199296ac1c521f145ce09f81bca1f3155c17184af0b4614fc35586a90cc93eee0a08f3c97c319cc3684693844a308a090d2fd01061a4a05ccbe10106) (q (ReplayFast.packedGroup 6 0x7721c3c0e107bd095e7cf8f790886095a05cc4431d160e4c7f58177003a003405c83868887013c3df440b81c63a2a1afc39306f905de0278ffd0117038402a404f8116013c06e8ec681173a2c0458f57040a3e7a05cc17502ee071403c80248117013c763808b1ef23e7c05c80d104af07e474540b9809e3b1c0bb804502ea095c7cf81c3004a0d347f5808b1ef20b9c16e8ef504b202e212bc40b1fd60d7c0458f7904ae3bd47cf844185ce0b7405883e5048e096464a440b80da3a2c0458387870e3de21afc35f075e3a2a1afc35f009e3b1c022806d1fd60e5c1c6900d1faa468c054913086bf013c7638045038605d40bb87b308820092045c17502ee0d7c2058e8b00d6022c3d98441869a3f541c68fea88170d7c0ba817707320e947f58fd500f21eca1afc04f1d8e01141af807100d601e403a8ef51d163fac1f28f9f081615740ee84431e763fac25484a1095e4a5c1508f19203e115c23a846508823862221c20f1f7d10ee017929705423c6480f8141271e0e02205c76b1d150d7e0278ec7008a070c0ba8177004a0d347f5825701063bd212bc04f01a63b1a027c093009e3bd41af82571d160e1e0fc8f9e86bf3de4038805484af013c77a809304ad022e0ba81770115013e049835f1d160e1c1f28feb00da013a1c3c3871ef202c41f984b30942024c1ee82e705aa05c416e82411f3e09641238aff1942025c5f2438786be3a2c049806b009d0d7e05883f3012601ec072427b82ba295a13bc4f5032d095e033804e83cb165c96181e283a73e8c0fc8f7c82f73e6c1cf8f9282d70f9c1f28fee82870e5c3ab41298a2201540b8817301ca02040de4107820e3d8c1098f74820f07e41008f9a81fb083c7b3409b80aa0034739809b1cc201c407e82d505ce04a407e805501363984039807100de39bc73982e705ba07dc73b81211d1e096c12486a9020d048600d801d0afe43e207ec055013639840388e6f01fa39ca083ce691cfe12a42578e9708fa11a463b409b9ce6015404d8e7f00f239bc07e8e7300aa026c73f807900ee0b7405882e704b239bc123816b038239a472e808700a2003416a81430aae048411d810703b905ae0b58e6e820f0a1425084af252e0a8473284571d26110407481450062238c005c00b020d050e7398055013639fc03c82e7001a0b54094c2410243468ca2540fd83f63a1a04dc0b101ca015407e8e6f00ea39a423284a9095e0dd423a8e5d1ce60b9c16a8173013609141258e8f02420904745822916ea02dc61f41218b164b5a04dc05501fa39bc03a8e69095212bc1ba8475013604842328e5d1ce60b9c16a82411d1608a4603412185ce02c416e825f00aa01d472e8e73001a0484094822507de39aa094c6fd1cf60e3c7348465095212bc1ba84751851048617380b105ba097c32285a300aa079403a8e6908ca3974028801b001a007416a84a1044608ec2b181dd0242147c2f04121877a0f4473d8035071e5174390872526561e143f6837e8137015403a8e6908ca12a4257837508ea026c74783e91959026e25484af06ea015403a84751cd211946568e6908ca12a4257837508ea026c64c40fd816239cc02a800d05ce0b5416e84a1095e07841238259289607ec0fb8e871cee468c2ae92970482077473282a11d26115c22080e50c9232dc13a82bd190d026e1ba8e5d1ce60b9c16a84a9095e0e6c1bb8e870c8e15fc309938304823a2c1148be9012b1a6c2394057867224e202ac02701c60152013c057004e02262c5930c81070f944b440278286015402b81c5004e05d40bb80891ff2020c1a68025007e081c0014083828602247fc900100aa015c0e280fd1f9a3afc0138fe307223794041408980aa015c17382dd011200fc3a881288113009c02a8057028602540e280fd05ce0b5411d92e7096612841ec80891866026c1e081d281373f441038f4c8113022404d83c118460e341d18fe681373f1c1f18fd8812b088c04d80950241026e01f88b8812b071407e809b012a0e8c76182251ea502560e2817b25ce02520bdc0fd013605ec0e9d44d1d4d05ee11283c11ea63d6c3e481348287015402b82e705ba1614094d45725c5048675f82250005026e0908eb6800b0f040024095896612a425084af1d7608947a84057804e015c04a9449096612a425084af25fa026a07ec17502ee0d2c020802481373db40f78f5080af025401380571d5607bc753405785ba0b9c04d8259096603f416a80950476015c02a802709420e540a183d902520f043498f4320be3b642be83e5010e091c9db4143872a05d40bb8041004a22dc4b2822507ca3b62094cf4d1dca3da411283e5048e2f9207ec09b01f904861128f4c81fb0b5417380950476013c25984a106960f6402b802705ba096407e812128a21ccca24409580ae0154013804f09660b9c0ba82dd094205dc0e187b3007e0f643a88025012a026c12c80fd024251449c186190c8604a47ba8edb1ed20e5c1f2805f218104a612381fb1de1048646f88e107820f9477240fd9d563a6c05cc3e5048e238204dc0d700a902561a68055004e3aec7e383c101ae0d347b682e705ba0964774824711bd022e0e1803f0049015e7b88055004e05d425084af02ee015c0fd81ef03ee3fe40018fb703861ecc01f9297263200947e68f11200a116c22288e5048e020e06b8eec80af) (ReplayFast.packedGroup 6 0x26239ac2ff287502ae2b280aa824315b4090472d87ee50b2395c2fb2785066e037819a88470d24211472785fe15f2220c31108810ec618183b08e47160c947438187524dea01bc037070105660ac92e08e4301a494e471b8602501238cc55d03b9018e03187b88bfb0fa43108577049616842fe4717809a44e2381c30b28211a4e26f94208b3f01349a7457d8992510a2a9c4c923d6510a2a4d0fb0fe208ea28fc4c302020c0c0bf451d899e104428840ab86d6137405540318c0e1b8a005c0870062002a28cc4ef02460652289c3b50982125a259c499094611a634293ee888319fc367443b861a4f0415443b1899606021afc2db059e0b8e2eb824085bb1a6c358427b8bbe1b4a0e9c3310c0e1b7a0c6c4f30dc21b7418d85ed2792065a0bdc6992731055e19985010dc61b843019398828f0ccc9ea4043808606349c59280824b151c3fb937a8243150c3e140b98b0a02e2083c06901da055c09c40fda1e644140f9902c81d3003497b40bd87a2178204dc33912a102660a692fa80a304cc23b404f8a8e0d82015c04f004f03f40138107013604a402a8079005303f4013809b0ac604a402a800d03b6088c09081dd05420a7c083807100ea014417384a905ba12bc05e82131fce3c547618f371de200ac0a08099005212cc12f901108fa405c125843a8133021c7f3856305aa12841f483e520223fe42d186450da217841de83d101320ec43919362817b03f40138107013604a402a80710ac600340ed822302420774150829f00ea014416a84a102f63e4c76f81251e0a3abc793808707d20f9401581411f463e5c03f85a30c8a1c6439186d121d2026204dc09b28b63e6a04dc2131cad009e07e8027013639cc743812917c500a62d180fd05c612bc083858b024249b40928213040a3f9c7788f371ea60d1402c856302520154761801d001a00a4043933f03ba076c14f82a104463c5433280e926c2091405e872b0e5a1c8c381879128ba14741af83bd21f63f42092c0fd02f63c9c7c98f9b288e08342b88f4706fa158c094879700aa3abc38f800d005201fca1981411e090486090821504263e22090cf811f3503f62ab8469038604a402a801d0242160407e85a30c864e6a07ec4690252009c04d827b01fa3e8c1078fc081fb009c2348129013609ec02a80fd00f20494220807103a60fa40a34125824a3e4a220d3af0c921f4a0e9cee3041e3b7a0a3c577004e11a4094809b04f6074c014805500a20df43cb871f028e01fa0e9ceaf041e3aca0a3c46902520154013809b04f603f4038807903a6110410781471e4d09ee354812188d204a402a80270136144c7d5820f03f23f147c281210b0a147a0e9c02708d204a404d805500ea01dc03780fd0242074c28c807d0a9209ec7c981f91ed9152676f81f91db509ee02a806f05ba01d4173825907d209eca2888808a33074c02a80510a3207e47578edf049a021c3da8f928a33220c7b1451389520b74289857f0dca11a42ab812900aa00340ee80270136161407e82a1252e15fc0e98583094212bc22b93f50ef21b646a4451388d204a402a800d2346155c0ee801d03860b8c25785190542144a28fc2e705ba01c412f81e88a33155c234812900aa00340ee801d004e026c0e182e705ba0b8c25780fd00e207a412f85a30a7e19dc33240fd8a3203f47b1451983f207f47c445138cca14fc2e288b0825301140944469804e110c2c284691ce639ac9808027040639dc73484a905ba128425786a908ee3a5c3708467116219243218e830a223a3c28586d91c8d11a601384430b0a12a425784691e8e3e349808f210d5211dc7af8467116212a42508649000614441d7850b1bc511a610482051f12144c23484b385ce0b749b093e525c911a616e84a90a264bb47d193011e4e06fc2c281c50aae0b8c2578fab0fe61aac2ba86d91f2611f47d38665068a11a432c85530965144e2c281c50fb643e2259c68f13be167c29f4443a8963d8c7a381f31ce511067958ee31f663acc0a4917884731c2c39a41298ac608e40ed4027825201a401341298966110c0b0803d02520214033806d01c6144c7db8f891dc63d9c7d98395088112ce09484b30a2712a425780dd00aa01ac036808108ea14642898f2303ee3c9a28ccf6d03ee3e4a289c14b08ca2a0a259c4431e563c240a282e709520b742578f6701ba035c7c4825900aa3b8c123806d010211d47d9846514b5110e03580268253059c0944177849a0fa4639412985ce0b7425084af0252009c006806700d601b403482591e463c9c76a8f3103f607bc1238f371e42048494b93191e7a05dc77f8f4108b60fa4797840b888a32aa0b5c3e917e904a6094800d00760152013c0e301ba009a094c12901c6021408f82e709520b74257806700d601b412c840b02421aa423e80b3088607bca288f711db63db47c2816b0875110e254811f095e11f416e82e704b23e5c76f8f931ec63e8c7d5816b049a10ee2348cac881751244618f9a8253038c2b181dd0252076a12bc5870c2105de25084af08ae4fd2094c23900aa019c25484a1057a04a205cc4150b39013e0278ffd081605dc05c900c82ef084c7cf40b981723f540bb800d009e3ff496982e705aa3e7c120820523463d5a05cc17700a2003405c8f9f04ae01ac03a8e8b1e76084c102820f201a3d5c7df855d0876))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef24ccc03d1332021214dd00120110a5e14d8296842b0b8416982ae83ff07fc8fa91fd042a419a0ffd017210207fc83c5017840207f4912501185e60bdc46748bda56e22f4176500d84c63062804cb7f04c62dc2802cc2f09222922800c26904de2dba7fed079029a452a3dcc0170f713cde33a8f369ddb0ccc776428989ae0a22118c0970b6a08c439342cb812e16d41654ff986461462330c1730cc206727f9c69327fa500a7f7c1cd04e244ca7f5c71728164d4c1ed4fe785722b427bac4a11eea00aa7f1c1cd19cd3f7e1b784589fb3158c0ef46618cc20bb277ac33302e21afc18b8ef49fab1bd44a64fd18666098409c4fcd8582059c74f4fc783ba006429382828cbf4ac432f84b49f8b176c7e0c67b0d9d3bb60b986bf256e3bb2330c0f30cc20a0a116c4d708a5049e0b68127045a060a7dfc18f238a08ea5acc0ff16b13eee27f93669f6f4dc4a0586ce9f670c2c3874fa78d2e3e9a7d7d081073641f27d5c6970d3a4fb27d3c69d287d3e8e2c693309e3b0bf436447058eba1c14145822e98b723847078c5d0b6a393a470cc5b0b62238262dcf1d18b52f8618a8be09f3f0c541764287850e35ba7cbc23b0b463e4e2b185e085270bec1498f4e986f0ccc35f8173256e30dc9674f8d8d364d9a61bc5c9186d3e2e39e872a85230bec07f82910e55198e331842d05053e262ea8f330d9d10be21786649f0b1cf47a74b5982062d6213dc31504f53c5678a89e48e1f135c3874293820a0a4a7c0c5d30d993df61908d709ef305ec7a9c4db1ea5391e2778e469eeb16bca074f538bb22f9633d86cc8edb136c36986d10b8e176487b457d8b0614fa146c67d0d6d0a2633e86cc845b0a34144876d0459049e17c81268597501c5f2857c850f3d4c69941278e761d04093875f05960a1c1164f71863e0cea7b6c5631ebd3da610c92b51ecf08f402287189ec719d49a24f5f807e07727adc0ff02a53d5e2ae823e9ea71bd46b64f518b0a01c2340c6810d6d3d3e17d84c5020a05fa7a6c03d02253d2e34c859c9e8f34cc7a1cd6d1e831bbc6b84f3d809a4502148c73f0ede0a4279dccd5056a34ca149d2c505253cde340853e9cef132c1818e7707613cce120823d0ce301148ba466d86a20d2c22945178ce2145c33647978c121e5a798c00d02293c369908f0c9e5f0aac02482a89e573b7c36749e389ea0c9c0ca4277864e09da4d1c9ed13c617c44d14f2780820f6a6e9cdd31a653c8e251819c9e433a543638e8c9e3b16dc7064f1986ee48da757c5991d5d3c564a586eb13d53c460e381c504b53c361538ee903b53c2e95e81da9e131b0c9bf4f05a0f205048c24f038a5a178a780c08900ea096277fc30525e51f4e36087d28113097c04482589df30c449ff400789aa001a77ad2b71de3137c0b89403186e168c3714eed89b61b4c2e38c368397199c0e54ee9854e159c1554ee598ba1bac62f4ee3842e3b2a166c74d05993b7e154856311c9201e40386da9db700f408a4ed997ca08ca76ac4ff03393b4e26a83d69d9717d43b24ec797ca08b2105c20b23f939de3a28e769d870cb41a04ebf86460c945ec4ebb8c061b7a75bc49908a93ace256849f08a908c63a0875f04613abe2c786ae9d4f13147534e9f9d3e46e49f190809d3f3a7c100820d233d3aae26282f51d4f04040bf4c378d7a46bc37185010b0e30da752d3bd06811ece35e830d0f6608f425082a10da93a7e82b81f520cd3a6e1b9911f008e08ea74bc30d0d0e176c3674e938baa1932747c20f042607e49034e8b83ee41aa3b3c3030ecd3a1e2cc86b49d0710ac34b867712a139de40086c89cdf421c36390829cd739a473c82111d1139a673a8f8b042a3e72732c0690265398617082409cbb0b8411d4e5b8d8e42520a9c30302a61d9a72cc68d0db5395e9f493610dbd22e612f82590b164f6a3d2c33111711dae2e8876a89b313643d24de3a6c2476c0f3807508f1374e15d8a848b7f0c4461945bd8baa110228ac5bf0a2a16f2676c685021a0ab2655c5870d4522e630586091171328633f86929933175c11f41578dc617fc0ab4c37a56204720e5c1cb055130ce2e986d2984b0864198860703a61fcc2c792c0984716bc8724bf589324fe23e2c6c3043a0bb20eac30d03aa1a0c15440cd82ea09f43e240cb819a032a5f4d41b17cb1d7c3a04be38cb208e23d0c07525c516ee3d085ba96eb10742894b3b8b4608f257fc5232761278617082d305ce1fb24efc2e105a60aa2065c0cb00492666084802492b72a146b281231741254613f8664847308e401b48e585520aac02481da918f27844f1853e9107220c463853e91c316cc61c48df84fe19dc23848c78dea2782461c4c709962d1a460c69b262522f613e802491730c343e292b704fe14fa441c6f513c51d9698e83230ec922063a381968fef181c32947f384b601c412f47eda56e374c17647dd863e2e823edc04523451f6618e8c7880e301c498647d384fe0bb23e4c2ed256e087429f47b3861a1eca3e1c1d5047d1efe953833a8f7b011c1b947b9803e04e232fc65f0a7d1ed610c830d00564abc11d4257a35e095c37147b3847a0a5e14b82ec8f4f140419986e48f4b043c0c747978c1614fa3c9c21d23c91e3e3a785128f1b043422c476b861a07543b4c21904791d5e30086050a7d1d461c690c0824b0ecc09240998752) (ReplayFast.packedGroup 6 0x2cbc0e68230880f2d042da8cdf1b1e0734203841900052d065a083550916363a5a0d1d709163f8a021c287005a155c2ae86a5168230ac6c2940308820a247e286cf1ea62ca466e8d7d182235e408281cd012e16d489f8043219530ae35286a90aba155c2ad82871682334415a86f91bd6360c0e68d471f8a1b342688c2a9bd71a942ab828716821be46a382890d9a13446ed4db5839a360e8e6843d238533ce6fa844119ed33466a3844119a12d06143802d0dea34a21c3cd410d363522143c59b1a8a1a94354855d0b36156c016855716820e1c6da8cf3050e2a9469a82ad02c2360a552caa523ae082484e4287805a1a94354855d0b36155c2ad8b41070e37ac69a84331c761bdc9c782869bd715742cd8db51bd626d46b14deb8b3600b46798d351b070aec5434cf399e6166c6a24cf38d4a1aa42ad8d8319e536d62cd8cd70b3635142cd802d1a6a1a94354855b056a33cc15a8d838d4a1aa42ab855d0b36156c0168b41070e1604363925b071e0ea49319393212133ce92e838f07521a94354858124ca4e4c84a4c2da4ba1b1c92d4b41a80611041448fc50d9e3d4c36684d1168236d46c1848b1b4d2d066f58b4119e637746168dc9056a04140e68097226a010c8634e4f8de2349271dcd6306aa35426f5cd63091635b21c3c59b1ae500b62ad85570b36157435486a5005a0e1a62ec4cd08a5316e83d838f20f930be844838f21152386836838f20d50e1e9bd8ea5070e37c46178271273206d467a8aa7039a0ae48d8438791c23a949bd81b518b637ac138937b037606bc62e8ad31436122c1188ac7070e2aca6f5d37b039a06ec62e939914e931762488d6e98b740140dd8c5c948b416c1c7905c91c34dec0dd8e4f092206d456b402d8d5215742cd85570ab600b452288e118b52a96363909f23b2082492e48e19d4a2a940dd88e1091641ca552c433271e2a946f5848f036a2b42552c48d091606d45524c5b948a00b42ad85570b36157435486a51d4a316c7f38ddd271e38ec24881b51589316e752937b070e3b4c0dd8c5a9da70e1c75286e921ba16dc6e48e15090a1a6c7034387a0a613541c38ed2a1bb30b463184850d363152839cdc90b6e30b2831c6c720c9414e255849d08a53f9e62685b71c012916016855b0aae166c2ae86a90d4a2912737c4f727b93836266896b08a5347682991f0948b39bc7528a45037606d407180dd1c1a3f9c9cc90631a393f9e15c8fe71562291c55281cd0802000a831ccf3092229ca68ecfe71a39383692d926921ba142c1e08e0c95a32b14568848b154939be8398a45948a39bc9138205239539be1078209237529168319091092b080c737402d8ab6155c2ae86a90d4a1254522802d007241ce07180dd07b5309e0828fee948b12542ad85570aba1a940da85b3273e4e3c5228c2b1476121c2468c2926fe309a522d073148a12142458a4326fe290285ac4d508a541ce248848f0912312c9bf8c52892b155c2cd855d0d5212540dd86f31d4a238224ac55b0aae157435486a50929414e93581f12435371e92d81f124211256016803901c606ec06e86f3092a1904001820324d1125692190d924620f041d08dc6805b00b48eb91cb23e21bcc1d4802f02a21252016c20903e600b492d926b24120ea437993a7092a05248c74039a16a427483190910de600e40f89073274e414c0a58495071e4da48524495887a1252798c0191e613a961838ea4a73f02a411f539b865a0c141a05399860a45041a0538f88264e2e267936d0a214dfe26a93bea6f70c2c36752a9899a4aa28e9d4390bc21b0c8e953638ece4e040ca534f8e564e0428c533d8ba60a227bcc289235e171c7bc5333861630ca998c3310dbd4ca62c18382a3cb171c8f25313816e4f22765c0b71d954bee17d817ea39f473c1d5839f24554b9e0eb81d9001a148c9864ef1862e3bc20a1c05f02853f1618a8fc4918712f4461442f85f650c2140c281085d4b8e173802b0b5e0b54120424380de090a2a9c2ff0aa54b869708d7d091a2a32970c49109162a4a96bc20703de485a6ecc487092212346ec52d586420c7463f52d38552114415352c581460dc2961c485091638da676c12b12f211fc4b849b5857e33b2095c485091626d2084c10902554abe83f81f323f53a2e745920303f24222745c20f1d154a7683d91f703fa487a947c56506e54a0618f8518a4ab01dc96c47bd8b2214fa1eac3d50f79473e917839324714696840907b072241f28bcc52325b1450616c82cf055103c60788114a27307bc102906ea1f3070c87c46d589be1b5288fce9f052e3e7473a8e6b84023d92734ce6b1cd1136618784d883d710a40f55105885204f2747c27f234939ae735820f04263ef20ffce8f03fd43e60e3823ca1ef158c2f450f5a3c20f6a6e1c48d1b8504ae216812aa1c3089c11290e0a1e741fc0fe91faa1d315642ae82a8a183430454984871b454306246847f152942e685c8ac7090e38da85cc48d08fe2b32847c48d1b55420e25f84bb09722d1282fc2ff04de154a747ce8f20be07ec1089068a0bf3a3c83881f7211d40861b780130a7d09f6051802483d709f40f5501f8a5614e42f4501b8ac64952095c27d02551d4e2918752a02f43ec22a82a508a51f2618687c896bb12f425f84b916b922564478401112940261348e9ea00315841b547bd8ac2)) (q (ReplayFast.packedGroup 6 0x157402e86590212399c0248719050a1afc7908cf3073e1b6474841099d2a00dc22287870fce3c8433540699cfa01748e28e670d561a9473c8e9908c60d8a02ec05d00d2042487d8aa487bf1b0c35e86490bc10e7e2bf87ca821301a402e810923c22a92171c4b1093e0f6409483d682130e7c08480490aba076c054806900ba0f7c1cf8109252e0b8c9d78b4108fa155473a81f71cf115561c981f91f1d11f674081fd1f690f7e1cf8109252e471438585810d610b8e258849f05c61c5c1ec864907bd0e7e034805d073e3cf4552439f893e12b4342845685c70ba416b82e282130424034805d0ce23a247f4839907a63fea084c05d00d24ce4084839f072237ac73e410980ba01a499c8e811fca0eac1e98fca8103037c12040698212019c02e80e300d6007436182e90d820b7c0e1825908fa1e940348fe51dd63dbc7ca8fe9048e157429f857f0e9a3fc2034c10901020174071847d0f4a01a40358067003a1b0c36081c3100e157429f85990aa911f6071810900ba1c5c87d82df05d2019c035825900d20b5c35f80812796184c2aa8fe51dd63dbc7ca8ff107ce11f22aac2df05d2096435f86130aaa05dc7928f291e6a3b5c79f83e508fb18b41238cb082ef0b7c17482590d7e184c23e8ee11eca05dc7d2447d8d7e184c23e8f731dba3dfc1f2862d049632c223ec4a70d7e184c16f819d08fa3bbc77d862d04920f8c658447d8d7e184c123847d20060f94639447d848e129c25683e91702295c65881f7024618b47dc8cad1ff61aa423e4555872e1552403cfd3071a3fea084c0e3007e021402e849f095a042479e846923c1042608483a1071e3f92084cfcb072a3f3a02ece5b1c7600fc0368085069a0ba425881c300ba037c06c8091004a11ec08493d888f70ba416b81d703ba158c120405d80ba396c71d8ee31176017472d8e3b1dc600fc03680850afa0d3436184b105d6129c24f84ad038615a479e870b08f643ec3de8fa30b12043422b9319075a201a771c03f00da02142be81c31fa615a43de8f771f3a07dc0b38fbc9cb701742be8e5b1fa63b4e2be81c30ad21ef46c14e5b80ba084c1008e5b26d23daa72dc1c30ad21ef47b24e3b8386017473e856913331ef4738857d13323a226f5ce8507a70f4c38b4dc79ce226660fd8e748aab3e640fd8f7280bb0e9c02e40e7869a0ba425882d70386037c04280910482009408481d680bb15f46da8e8900da15542be8db51d1201b401f834d03861ef40ee8f7700160e847fd400b83820a14042813f06860ba425880d901be3bcc762809100ba00944cc80e71e2e10fc005457d838615742be4db5a6d2360e7bb81f91f391ef636186c1069a1ef268ec63f0c4a3e9266ec391006d02f636186bd0c3218fc3198e85017a3a321e9c04d05d20b5c1e94c5d8d860ba416f86bf0b1242dc12c861687a70f4c97f824080af0d0402b457d8d861b041a6857c985b327c2f88c9a98570f141b04b419ce23dbc1c98f6a954b2a9473e839d1f952a961c783a91d0122ee1d383ad1f9d201e17482df04b63e647b990030c4e092463d90ff260e077a3d2c7a5072e0e8c7e547a59fca0e447e7474d87ce31ca032cf7300ca3f92385c6c30d82070c1a585690a7d0d762a5843d077e0d72338cfe91fa60e4c74445458a8e15147ee45798aca4aa228bc2bd25e5125627a8325263a17ec3a68806892710542eb865088d702dc771445d8d7e1e9221dc31109a24ffa203c32d0dc10a1e1508670846301a401e8578839f0524232849280870f1401a88bb08b900e692f838f24b100b602182870ab6155c2ae86a90d4a073c203802d154a0ea401c849520c500b60e782870ab6155c2ae86a90d4a1604016823123ae4f6c6e342318d8e18dc91a402d839e0a1c02186a5071e00b43638637247e16049c9402d80860e3c2ab855d0d521a94016928d26d23472016c043071e073c14386f50dce1bcc20382310aae157421e802d23be080c91d402d805a156c2cd86a527ae1a6c2358e5318ba36aa203c6a50d5215742ab855b050e073c0218c2d0752101c1c7858108764e4c931443b8d8e0f8493244079cb600e21b2d36904b1073e0e78231005a34da0e7c231039e303414382750462010c2ad85570aba1aa4352843b047e101c1b280df284d0d962ab86a50aba1aa421d823106c9101e13a8365244e18d49114365856a33620e7c28704ea010c2ad855d080e2d0402182870ab6155c2a086a90d4a073c9189227071e07c491d936923fd073e0e781cd0b6a08ac28b8c2b0c6a491c1b2922c8a2f509c104907b210e0d961b2870b0a2d30ae61580df21a130ae1b287870fce145c06f90da968309d48d9838f075246d41f09056880f0a1c13a855b0aba1a9420391b304ea10f48df44078d4a1aa42ad8287008609d45a081f1041215742038c2b055933460b0939c985730ac01e8cd123ee05849c64cd1874210f40719246985741ec21e9086968348a421e921e880f1a94354855d0ab6334466c823180860a1c016855b0aae166c2ae86a90d4a500c22082891f8a3d4c36684d1046209d42038b410df230ac668c2b51b6930ae67e83550b6a48c25a0cb410df2343a5a0c2b5039a472c2da86f91bfd101e20386f91895101e20386f91871101e20382b50df22fe2203c3550806106492c42318462305c2458c1a846309c42038ce31b16) (ReplayFast.packedGroup 6 0x34498c92971dde401c789845b07d2102a04dc54d039e1e049959372810700140348fff00ae400c7cc8621002a468c17482d704820b7c04186511f720d0404d4057800a01a47ff855d00ba1b0c17486c105ae0b7c0e1857f0a7e00548d18f990482020c02b8fb8810700141bc8069093e1af42569297050e3c4c22d9007088a01fe36389c4800b0de403482e300ba1b0c36081c3000a01fc2ae857f0a7e00548d1814105d20b5c1208083077e2582041cfa101061f847bd81f901a23a32041c0831ded050636186bd0c86178203fc37902820efc1e0807f201e04a4762407f800a0de40a083c10d861b0435e86bf081a01fc09485631d620e0474e933f02860f94231407f800a0de40a083c1081a15c41df83890c32017403f83e50aa90e2603482e30132403c20681e4828301a4171805d028202641c4900f0c963e721c4c06905c6050404c800500ba0ba416b86bf03ca10340498241071200fc78543898a8a1e920f2c6c305d20b7c35f860d0c26162c12c4141800a0de402e8619028215440948ec503ca103474e407f8ae2017477b807f1dc2162c1098e630d2249b477e8ed70712018a206c7e1070210347b2821301a239c2206c20103f6034473a43819d6207ec75641e58a8e15c49b58758828301a432a83790c32050401a800500ba158c0f28f9d07023bcc3f08f7687030de403482e300ba127c35e86bf095a07e40fb8e891f7a4c6423e8381202a116c78b8361088a1e147028e030f521ba4207414180be0f943a8407f9de63b840fd8edc800b0de403482e300ba1b0c35e81c3000a1e5430c807f203a04a42b185e91d9a0f040a0901303cb15c42a381e482831b044b0859927d901fe002837900ba15341df840d1d22016401783610f164b3438f87cf0f963e9410781f900fe3f0c7bf929726023c7c0a08f3e8f97404c2b8837a881b0de41df85af0f2a001403482e30c9e017417482d7253637041f2840d1df51e56002806906f20b8c02e8099203a0efc7d2864b8c7237222a2c6311b9110360688240800b01a41718379081a0f8c002805d0bfa026480786251ba9026636186bd1f25001603482e306f210341f1805d0d861b0435e81c30c3215142b185e9000a25a49f6400586f20f8c094806905c61b0c35e85630bd2088c002805d0c960f047588211042607ec75a8e5f1d5a11f498c803f0b1e026476781dd1da21c761428be28c970f8c03482e300ba3702002c0051d89151603482e306f2192c206c3e300ba1b0c36081c30aba15142ae83e30d861af42c285990bc217f417482df04b610322fec3bf0c3e37e2206cf7b1f4218b41248cb086f301a4171805d0d861b0435e86bf03863f3c1bc8fd30aba10347eb85e10c863f6c1f189690a7e16043f58fe0881b0de47e980691f9e1b0c35f840d0c32187c9638fda881b01a47e787cb1fb60f8c3e58fdb0aee01a42068fcf05c601746e085fd07861f8c75c879506fa016438e47cb881a16bc1bc8fd30aba1b0c17486c105ae070c2bf853f002a076c12087e11ed63e3c0fc871d81a239f22fec3791fa6157402e81c31f1e17f42b5857f0b0a3f6c7b585a1270917f636186c10a8b25a429f440d86f23f4c2ae80691f9e01740e18ee707ca15143c8840d1f1d151636186c126861c047b58fdb12d24cfa206c3e50d861b0435e86bf0f521c7420685fd1fb615fc29f846393561ba44d7437980d23f3c02e857106f23b9c3ac87950fa23e3c02e8211042618fc7d88e7d263215142cb43798f9615c40348fcf00ba3e3c108821303f618fc7d88e7d1ed6019c98c92e50a8a3f842cb87cd2656118c1bc47eb8db2375a3e5c0691f9e0f8c1f28fdb1dce1f843c3cf6b03f63e3a3acc05f07ca4c9a21fc6c10d7a1a2c35286ab050a402c7dc843f0001154603486548703151c2a89014839f00d4615412581ba3b2204cc3bf07823c6c0948ea280d301a402e86c10d7a038c0928fd31d1201640e78567238a3acc78b868b0132053421f82a102d21c1c7de901903fa4e9c7bb41cf80d204947e980e31d12017480a843d07021e043c3932b25f24e5c0e790191e724e9c6c1412581c6049473e82131f1d049603480e30d821af473481250e9b159c8e282a11d661a2a092c06901c615c4734854700ba1b0424f84ad08a61d342b1847d024a3a5473a8e67087a07ec01b89711ce24b3401987cf0eb23a42092c6bd0d7e084c7d4843d024a377c3738de08e9b12b424f845301c601743a68e9504263ea23a6c74d0f4b3a341098fa08e9b1af421e86c71bbd00060a7846300021c1a338c14b226d19ae9b580628aab3bdc7eb805f0a8e25ca23ec04923dd01a606d806882d705ac2fa85fb1be505ae6eb85f31ba901a6070855d073e0b7c174825f00ba01a47588ecd1d3a092c1f48c9480d315741cf82df05d2097c034805d0d8612c436082d7094e127c25681c308fa09048d18015001a14fc466856b02d63e949818fdb0f6e407223ec55d073e017432487eb275e15ac0b583639f4a07e47bf416b86c63d947708087049a05aa1b1cde503f23b72034c0e300d2192473a855d00ba0ba416f86bd0d7e0e7c9d78e911ce2096c1248c9f19361b9c64e4069821201a47464109a536020617482d7010101a673e854d00d23a5473e855d0d861b0424f86bd095a070c0848e990b0214fc2298f21087a2712084ce951cfa))) (q (q (ReplayFast.packedGroup 6 0xbc79e40638b2a001479e802f1b8d015e1f1804f8db238ba01bc0370e2d010e34286b6806f02a487d403588fa45da017c07b05d20bac16f8e690426447a005c5af07e6001438b84b1093e43ec05483dc800b00149b4800b000a15f40348d82801307e47bb4005800a00247f4809b0015002600580051f9600bc00483f305c601740e1855d006a3fb42a683bf06c21e143eb80430446013c01b8ff0809f187c9d14043800a3f2c00480351fda0efc005802f00ba15341b087810aba0d0c36186c103864a848d180150a7e16140b28f6f1fea07f41508fb4801700241f982e3000a017417482d70386002c2ae857d1f963a0494d80351fda09041df80371fe23704068804e806f1b0c360857f12c214fa01ac0050afa3f2c2ae800907e60b8c02e86c30d821afc0e1812902823af47f883c112c214fc2c087c11fed002e002800b1d0200147f48f950286001402e80091f963fa401a8fed1f2a00dc75e83f305c6010c7f8864f01a217f4027c3e71dd5010e00280091fd200d41f987e10caa079201bc54700861edc0a18ff10fc23baa01ac0051f96151c00483f305c60174094809900ae3af47ca8619044600d41e081e30f0a4b3439287cf28ba3bac0a187e11fe215b42cb400b8386002c01b804f1d1a158c3de8dc6809f013c0318125009e01e403186c3203a16242a380090d7e078c96687cf271201742cb857326d23dea031c34d0d861b040e185630f7a14fc2c4806280f30d3436186c103863f5c7ed85630b1214fa027c1c3009e3f5c2b187bd0f0d013e02e856d001218942a385970f9e4b340f181c3024a04a42b187bd070100de005834d00120fcc171805d0d860ba436082df0386403c7e981290ac63b143de853f1f3a0f047bb85892026096c1248c92801701740058037009e3f4c06b8ef301ba3e743db8ec4809f013c9b48786809f4da400483bf0c6216bc1a683f305c6017436186c1093e12b40e180630b1214fc2b3804f1f06114c21e86551c01013e2b981fb009e3ea2031cf7f03f63e9201bc00b069a002402e86c30d82070c7448e911cfa162429f85671d2a00dc027c37b0f9e4b341ae40379d1215cc2b78e711d3201e4972400b801639d4004800b1cfa0efc30f85ed0b5e0fcc17182e905be013c3278ca726d2096a005c0090c3e17b42d783f305c6017400580630c9e00dc30f85ed05d20b7c03f80d104be476c0fd8f6a80ff16bc17482d704823ae41e182291875018e02e800907e60b8c30f85ed0b5e0fcc7c7864f006f0efc6e4400b8012187c2d78fd3077e17b400483f305c601743278dc88013001403180090b5e002c01b807f01c63a2203fc57d02123a0201bc00b00c60024002805d0d861b0424f86bd095a070c0408fcb1fd20d0c2a6855d01ce4a5c05c8f0f08b63fd401b84450f02059403f853e82cb15ac2bf85810b0a3fc47fb8f6f0b4219640e086fe81cf00147da820f1f290206005857d1b69002e00580630102039c07180831d21039e00280e31d010206002809b26d201a61098e6a8017018c005806901c6020205cc6c10d7a1d32040ce7526d239aa034c0051f29002e03180090b5e002c034803f00da036404080e722f2076a034c0630016084c0fd93691ce1013e122824923b639c2005c005001201742a18fcb00863af410980df1d010026002805d00163f2c7f685631f2a01a47f480b91d0200fc0ee8285009e3fc431382111f6a4c6414f8ff500123c3a027c0b91d02406c11181291d7a00d40348fe91f2a01743228099077a013c3c2872528ba3bac3f0814383f63dba05cc0691fd2026e1098f9480d3158c1ef86491f2a017417482df01720e7c7b78ff104b609245f3400b83860d342be80691fa6403c2b187bd1f3a3ddc0fc8e89007e01b400581dc81074da462e4069a6d201a47b2820101c639d2034c1fb0426038c7384063800a3f9403193691ee5018e0028fe50afa3fec0fd8f9880af1b0c35e90f68013151c01b8239259a146c6e8400580ba01a41bc800500ae3fec2b885470106401c0318fff0012026c760935302420a7c7898cdd259a1f3c7cc86330b2d026e03482e306f2001402b8ffb0106401c03180091ffe15c402e809b25560a7c090cfb904223e6204dc547039e4b343e783c5200e127c35e84ad1e26116c2228c351c0616cc2cb406380ba04a42b18f99042608440fd8e851f723dcc01f869108fa11ec805871d1e250026111837900d2001402b8ffb0a8e01747ff809b2006168430d80091d820f142dd81ce801300140348fff00ae3fec04d90030c3616841bc8083200e151c2b8834500ba070c0228f990c9e084c10881fb1d0a3ee47b986912016196409087cf0f9a4b343e3932b006e0024405837f00c61c04789845f1e6a3bbc0b28242813700140348fff06f2015c7fd85470ae201747cc821303f618cc7428f730d22162c805926d0cd63cd2041cf990426084474293191f71015e002837900d201742ae8057238a3c4c759843e80af01a4002805d05c6157402b814120063e640948ec11bca3bbc7a8800500d2401c171855d00ae05048018f9906f2017417482df093e12b47b9825b049207dc7dc92971e26116c2228c9680af1574002837900d20dd402e86c305d21b0416f849f095a070c7ff80572006020c29f85810b0a402c7b9806501363b047cc825b049207e40fb8e851f72) (ReplayFast.packedGroup 6 0xe4491b43d3816209da1e1c00104790b2e17f82ca87830c2c1a043bf8b6a1cd2073c01501ce26221c4cca10379041e19b81bc81cf0e2408380e687130e2400a86f71309084619882108713022c00a832d04c20e244bc848710550e260da808a87030ccc13040e781ce33b21bfc6a50ca90df6191934e86f70c141bcc32d06c10d8e1828361857a0d021aed31d076a02dc1fb93c886a31a143c6434f8ba6500a1a6c3150baa1b3a1a5c315279d0bae0e6826f23610b9613282e3842e0a1e05b876484870fe4a004239814e1362116c19527023d3a109c5d5281d0846303825e83cb17543b441e3865a09820eec1b50109073e8d781bc838313cc0b7841d0f1e4a020bbc4dd014e063a0b2c4df01c2058618b818e8287038426c414189b63be209ac67f06220aaa095d1bf235a07e483241258d1a11e2090c7470325022e00a893881031d1428940638952022c288401d802a00740dd8938803b0054090801d0116143c04080630d7a26243758984824300544b4812112fe0054095898906421bac4c284d10876041c28888f912e213dc27d8979112604940d88866824b13149a781248257005427c851d0a22258425b84d109a613341da898510ce25c435c816d01ce25e4275841d0eea1cec28f8125836e20aa090c0150dea1bbc4c28989013313449e8405989ee11d2026d23b236a08ac869403986524cda00ac015003a01640428039069a0d2c0db81b502b605844a684850916252402689428073026401c40bda4720e9c915403980720d341c783a1017a497c19c923680730d341a58039017b005400e878900b100e601c833924560e549164039869a0d2c01c839524ad026e27b85108133038c02cc05907520e741a5834d00ce007491581f926f2482a033c39d07660ea4938405981360d341a5806700b214a400a80bd0c92026422081dd0d5629146178121071e080c83d4121840641f205ec34d069602f4084c38f0736426a04cc0990136041c092806700b214c4294834d003a00541a583510c92110436681dd0932291423986a9261a30bc0f888e0820f19f4090409b81322494497809b0dd224d204dc09b01ce121424881b51079026e37486f712b2039c242894880d30c1c979406780ce041c04c834b069a2a9429b8531069e0d441c7809b00d204ac33e84db024a12d427e81090c1a122c4d190a6825701a41a6834b00ce041c1c783a721461a9404c8351025604d424584910282274c4df884708f2055496e41418dda1bcc4ff80e713b104d629b85310a520d3429d8351118e27344f484730dce13f44f6412b8a6e14c4294853b0912121442088c713d206d47ea406982560162033c107013214dc2988529069a14ec034845f071e121409288c700ce04844ca85e113d216c4852412b81321062090c34b06a208b2084c9bf13721bb44e54069820e026429b8529069a0d2c1a8838f00d20494033845309ae178409090a480d314a41a68107071e42a404c853706960d44084806708a6126426b80690bc2429436389f313d21bb44ff4109820e10f404c89bf13721be44a18107087a026408441258256273424089b8824326444e985b113b104264dc8491036a20da043c08712c5041e1a585290a620d3484b839b0b3a426a073c4fd00d102661a5834d154a016404c838f073a39ec04040bda12e02e61d390a281370d341a587791cfd026602c834b069a2a9404c8e7f0101026602c834b069a2a943bc8081869e0d44287850d0969016602c834d069601fc84b8395213101fe1d0838f214101661d4805880f30c1428b4069869a0d4404a406789aa19b2032c79b078d018e35f84f925610176745929c80b30d341a583af073a49ba02bc4f90a39013e291852d0bc901362128eb727b9010e0af93c4805f473c8d2400b88aa4fac22b40099342228405b88e6800b4b3ca0184d103790006002800b005e00240218fb9000a1c2c2b58f3d050a017425384ad009a3fec2be85810b0a3f94805847300ca19c438380011e6a054478981071d09013601780090242010e0028f3d054215a423e849f095a115c8f0402f87a60012005c43323c10026002804f001600242ca80431e79002e8f0800480130024017800b000a1c2c79e8717009a017487d91e1009e015c7f68fe91f2a175c2bf8ff10c5a351202bc3f305d20b5c02b810d04620214033806b279605dc7928f2d03ee3ca202bc2d705ca1a14155404f800a478487d80090ad212b401ad319006900be00283531dc500260028009005e013c76980050e163fa42c28f9503f23dba027c02f0012026c0e180050ad21ef42ca8069005f00140048569038626647404009805e0fcc361800506961b042b48009267e1c2c2c785850d7e194c0278213202640643168056809f0fcc32986bf1f3a3e947d68d1d00ad00be1f986c3000a0d2c360856900124cfc385858f0b0a3a247488e991a3a0f8c32986bf009d0026002870b0ad201640048e75017a18b4744857f1d21002602c802f0c7e18b41b1800500121c2a017c059000a1c2c79e8063005e3e72031c57f0c523e9202cc0050e16017403180591f3a3d942bf8fa507c64d0c8b6879080b30174002870b00c601e402c80098afe002202cc059000a1c2c2b5805d03f23dfc1f1837d0f221ea4997813480f30ba416f8e751ce23a242bf825b1d220f8c1248c9480d3)) (q (ReplayFast.packedGroup 6 0x1bd4028841725ee26ec4fa89cf0d3619c2028c05113b626c427c84cd0a21014600d802309ee144424d84cd138e1a6c028446580c623f447b8887121213343b3873b0e8e4a0448084f708671bd4288841712090e6640e80230026044c1cc88f2874b1bac486439980c60e64334848f13010e66295853d00c610cc3458911056e0b048ad43938202040c42c417d82fa0e4c8b183a522b90e4e1c9839922bd05f6820903f071a410a031c1b111e6004c01181b702261f343e787d105f6018c41980ff037624fc233809302fa1cec3a3928101c21192233c7cf106603fc15b84c50f9e25b4295801308260dcc071846722ae0ea481e44c5863e1344288809909ee26c49a787c9099210444c544678a6614ac009801b0f7e105c20980e30d5626ec1b9896d25ee09d4017406380c6123c48a446589a2144427b891c80c7134400d8063098a041429981bb1e9e208439d873f063e1d1c40187af0fae144404c84e109ee213c0ca819710724b64418846508ce458c1f386da8faf134435e8539004214343df84130cce0eec4168827096a0d5420d84468fa3008c00981b702261f3c3e8886a8f9f13443e747d1901a123c43147cd8046004c0db8113034e13443e6889b0f9f19f422b87bf12d51f36408848f111d1046268851d0822174c9fc47cb856a24423e4c9c70dde26ea3e3c93b06aa24da3e0c3b525651efe26885390a561b349f98417082617923dec84f0dd6212a3dbc4fd1f191ea600980230392070c15482a70d0a04523d2c1c90386503447947979166205407f88548f2b13e4a0b479189d213d42798e2a8f1f1a6434a857105111e362e0878d25da126425292cf05a616b23c6c2cf05b64b3c24e85ac8f170fe49e94787856a0cea372c6070dc905560aa93208067097c01982588f0b019c03f87798212425a065c25f1e22032a3b2c35121f626d2382c6b909861dca203cd350dee35b42038d67036e1de45434407880e06dc54344078d3613e43ac84070a07109433892ad08ed101e27c869b080e34d40b88b23235e2e8c130833118f6358c7558d5d03171da439d4189844247920b8cd5d031206c46b681af1a6a1bc437b87651aea35cc5d18ca1062e0c7c66b82f102e20fdc6a881a90e0a09ec5438c7b18160adc98e82650f7d06260d78d35036235b40c480a71aa21bdc6b981a9150e03840c2818b0d2619f477c8d6319ae040c6ae83f7229d06260c481b11ada06bc69a86f10dee35d46b986930e1e500c2af8d63014e35440528c0b0bca09942d18c7b0a06504a3b2c1b11ada06bc69a89270de21bdc6ba8ef11ae51c160d88d6d035e34d449386f71ae6186c350c6990c164cc234fc6a10d3e14fa0c7c7051e3905c63b28c0b0de235d449386f71ae63bc45d183170e1e358c34986732806157c26f86bd02e2063c3c28d510c361a6423f8d670eb217b430582e518f51e166b183bd0a0617942d185a50dba12d434d935c8ecb1bc46ba89270dee35cc7788ba3062e1c3c6b194030d26157c2e4876504f605ec1988d5118f60ed405b8503031914a610c8259256a14a411d45eb88ae17ac229475989fa1b72281c503174613ec27f87591ad9140e6ae85031ada13dc3c28d668a07140c6ba84fd0eb1140e28281910dae140c27b84fd1ada35d42468a87036a1bc469a478589f206ec0db8d751a6a2a1c35d81c08f03134427b8511051219f495493bf00964bfa3bcc4891a891db663d87698e8e4c723b2c315124e1d5c6b6870f04c2358c3acc47f1acd1d5e27c84d10dc21c1c9764751a6264c723a6cac715261bac564472589f2184a38fc6d10932128437092b702f51c76188867f1e551c2e18a8be11f8a4b3c2e4853e8e0f161c96785a302391c0603983848dff168c2c4853e8d231c3c14482d1059e11c436f86030ae119c627b9394811b169404683ba802b005490e466d802a3de2335c0152041192e00a87c88c63005445e4629802a3cda312c0151f4d187e00a8faa8c3700543b645fd802a1e5a065c0150195117600a845c8bc300543f645bb802a27820abc01502ad05ee00a817a806700540194597802a4fb22c5c0150ead15f600a942e8ae70054a1b4571802a50aa2b7c015287d0b0e00a82c2813b005404e456d802a4cfa08ec015023914fe00a853e804b0054012456ba5fa00346e2455589fa1a6c36e455180820db22a1c0010a863d24758822b1f4107ee000820703f63d122a3c20703de3dda2a2c0011cda089c7464543800215142a18f588a8b089c1128ec88a8708a4754453b83de0814738453780023d947a481f31ce914c62988537197e17c466145378bf617d472545319c5232b42f98e2482d705ac6168c9484fb005404f827c89a743042694529802a158c019451b80224d5226ec6490d9d134e6d28dad09062a5a258cc51091a292a254c0c9065e4b7a253c32f2755127e27c86dc87830cb41e0447b814a08ea231c2ff1d4d082e193851881171f940458203040e07bc903408b811607c41054445865a1b7a21fc15f08f110f6115822524850f0e17483c28833000c89c92ae803b08140f7820720e1005600a801d1249039e8d091b103f24162045d1f503ea489200ac0e70dd224bc07384190de2022c7d9801512e21234415441981ce06d4378808a881f137c33e840d8232063a205c7bf25010f8e93392590722497a1efd241245a) (q (ReplayFast.packedGroup 6 0x208415f88f6904f05140a69048900f004c00d8788874b0e9447b440f904e103a219c88d08660cfc403488d92ae0c9c192888d067e236a466c1c703864eec0d948c792421bdc49548a792a616dc49d48a1911a229c37b88a0917b06c402b48b38fd6015a0d6c7eb035a015a031c40f0fd6018a441c2bf0e39209e00d8023104e06f229ec6f91241103e29c85330a5614f42078883129521f6a018441100e22cc378899b10fa234c48688bb856a417a459c903056a21ca441c9eb0dde231a0dcc5390a6614ac29e81b91296220c4f2487390e623242a989929157025c5f487269147253c4a58405127520c645a885f012e24ea413cfd1028d06e641386f70371209e4a986f913dd1f3e15d881c87270e4c78a44c5865e20c21c9c393098a255a073c1c50386039c41387ce91374fa49b086dc9127194c2d18654911f13dc1cc488789ae19f414485cd0b821b4435682d10b324d1429f4681805a1a0243cc4c7076a125a36ac3170da921d62ac85570d9921be150917490d70044006813890cf00fc9c6486382ea0274971485b8de21ba454d478f9e7a0f6a0c1c0f903051a463c7867d0d2110f621e90d482130e74084407f875201fa235c26708d520ae188882a90b3133404d46e586621b9242ac4cd277d16ee16d85ba879f05c4591408d879e02321e1c55d1ebd0b5e16b83c28f27172c3c9400180023d12427c0011cd9211e0008f48830f058c14e8187022d049e17f812690870c4c7df429780020a5a420c315186d16ee17485ba907b13f434f86e09073015c4734811862a204241bc0a9193120ce0e381c90d7e0cb417648318d7a3e7a416c8db016e24f23d7c33105d911ee189847a8a8740444168ca10a85018e03187ae905b0bcc17a8854905707240e1940c904f07140e1820581ce07bc1029068804f009c0d948118baa43e22a3c1c5038e151a0f2c31503c9203649f848b126d103e20789570dda253a3e5c7cb11e5202e0e281c3218a43340f890ce900f0c8418e88ee886310c49b747ed8c8a09723f5c43b00a11f8e17a84c902fd151e19885468f5307240e1830d054d0e961d2890280af1ea40db805712561f8c3f2c01b00460e04232c13308ca11e238ac7150a211ea602b869b0fc90dfe0e481c32275015e49580570dea249a02bc7e509f2069c028892b0d721ea4167830d0dc2006c29992d9082e06dc27c852b0026008c0e180570a22407c2669347022a0dfc15686a9010a1e144138975090625b23d4c417036e014427c85330a56004c00d80230392070c3d480570a2213349a38115055e1aac96c80850f0a209c4ba888f12ca25b40e0895c8fcb24ac3f1c6eb12611f8618e87a5067e235a3ebc26506750d860b983608f931cec393428b8a86004c01181c3034e068c19f883f1192240c439811311ce03fc0b6831d04ca085c8998f0722aa0cec145932c8f7f136c7c047a5863e22222a3c60704b51516126824b23f50cfe0e281c7065e0cfa2a1c2f105e622ca262c6e912a5103e37c86f113e90e9637b890887271bdc37889fa86c31afc19992b683f707ec3df8832845744cc85f822b22a507ee1c983a511f9058626f816083bb004c011840e83731bcc4a741b383ba07ec1968931050a0b3c15e87a512561ba449081b903661ea20fdc05103f60774196830992621ba449041fb83ba0cac44481dd03f60ca446b41fb83f61cf449588f31f66246c7a781af10b507ee3a4931d123107761b081dd0d7a1afc02881fb119e234c37488c883f707740e281c303f616bc2a180dd0a6e14ec2a281f91e8907ee0ee836100a213140fd86a906121af435f81c30f9227ec4f289090dda1b640e6854713dd1f260ee836100a213140fd86a906121afc49885390a6614ac29e81c30dd21b9c36c8903118e07342a3cf590c863d72262c1dd05ae0d021b0c1dd05ae0d82184c1c503863eb47b081ef1f0d07ee0e281c303f63e747a481f51ec907ee0e281c303f6151c7aa41dd8612004c00d81dc86131314182830911e51e5e0e281c3219a40940f990c4898b07140e381c90386110c176412b82561f2490081f3210d0cfe064825886130cfc18483050026008c0da81a502261e5c26247d181ce1f3e83c81f323e9131600d8023026613123cbc1c503861e5c07381f7041e41523cbc0230026044c0e281cd03de08143cb9038898b207415c8f0509891f36009801b0109009e0e381c9060e43e401382ec8bbf177c18a90f88f9308140f790768f7f2064082880c874b03fc435406380c60e944fd47af92a6253c37389568cd7167404544e1863a235a262c1c503860ae4073914b08cf07bc8a244658a66006c97b4433863e0c8445543a58dde27ba031c6eb0dea27d2028c1b70362014403183931039018e02881b7036206ec03183a51066212c41084cd086613e428884170dea210a219c7bd10410e96031846501fe23f447b8909099a0e94031890911ee13e4219446580c621ac42f8879099a1bac37a887d10ea13e41ccc4170a2101460db881d036e06c40dd83990046004c089805110d6119c437848910c501460db81b10376069c1cc80230026044c03184651222069c028889b114e133437588ab09f2144420b86f51145014602889c108ce2754244898088cf133429c85330a5614f427b84250a221154209866a80a30c7c0d381b70a66006c37584cb269e) (ReplayFast.packedGroup 6 0x221a0e2c0090d21070e00488628373002441e41b380121bfa0d6c0090d3d06860048706830f0024385417b80121d5a0b4c00904f90056004801482cf002433641638012197a0adc0090c51055e0048624827b002430f412b8012186a08ec0090bf9046e0048156821f00240bd410d8012165a07ec0090b1503ee004857c81cf00242b940d1801215c204ec0090add018e00482c280c3002404e402780121eea012c0090239008e004853e80430024012401394f228dc1328a4e8013008400487eb0a7a004c4934021802600240108023004e035c03087eb081d0186010802701ba002418b86930cfe0772013c02700260084011894f001207140e187eb01a222d41388e9f00c61aac3548693039d009e0108023104200243f580d1021d008e00486bd119a009c19e80dd01ce20ac47982b9103900860da80090026253c09f81c5038606dc0d4885f0042008c0b1815d111a034445a82711fde073474f80fb22de1aac3548061025503460048013038a071c0e183150bbe08ec45180e10831008e073882b0f950086299852b038a070c0b3866a803717ec1714013801220440d9801b0fd6252c010880d0a56004c33e933d1fbd008614780208037006c009802101fa0214004881103921c743f580230366046c21980d1021a0ad448186f1121903460098021001214e4299852b038a071c99e85d3186610541b88651059e0f6c30b80d104b1046e00d8013004207140e180fd01160214004881103921c743f5802303661af429c85330a56151c27087cb021a136c99e85d3186610543df83710ca20b3c35283d7094a4d62086c0e3035221cc285922281fb00840b387cd0041008e137815a8043008c004881103661fac07e810d12962084087802104c6236c19f83890581043e0d9800903921c7407382b911ed0436004881100461fac07e81b3038a070c1378e9f021a0acc35580210d2620fc4bd848f136e1a2414581bc821b00240e4871d01ce0aec15a88188043070c0e28e9f0012204401187eb01fa004c01086ab0d26142c20c84150c92137405782890882061c0fd822a81fb232440a8491116d008e0db81c3038a043474f8009102206cc0e488830352008c3cb810f082a191c324883101fa036c35586a904ba137443e82cf0dbd043e08681c3038a3a7c0d480230f2e072400488111106106407281a3016203f415986ab0f7e06cc41885430fc20cec439877b112a141c44040fd801220440d987cb01cd008e00981c3038a043474f852b001203f41b881c91022220c35e85390a66006c0118021015e046c26d85d3186610541eb86cd0ca20b3c25584a50d4a1aac97b935908e605a419f813c821b002440881b702b609bc0868009102206cc406894a821b00244088689021a06a40db815b267a043a0adc1b3116a232413486f1115e151c469410f836607140e1826f11ee20c40e6902303f2430a086c00901fb20440098021267a50940574009801206cc18390f90b5e00ac41980fd0376002207ec3091255015e899914303ea4542028c1f704064152004c0090e6e0e4c2a381b8801300240e381c3122209bc13488af11d611ec37b88388013015c07e810d00121a6c02882bf0fc904360868057057e056a086c1c5038604343e68e9e821b015c07e81a10036008c354846480af03f402b852b038a004c14e839300c613dc28e836f06fe0174073810f00a206b408687c7127d0a7607e81a100ae006c29992f70d364e9423c410f8f9e244207ec91d053a068407e805100ae0afc159891111661e94087836105ee0cec3bd874711124a0440e43619096120c4e040fd853a00260dc81a100ae071400d81c30042471c1c988a10a8e033c07e800906c21bdc416436191d602dc4d3429d8a66006c96c81a1038a070c045829d06c20f94463857a87cb14cc295859d06fe0f942a3857b057606b43de457b926e24f41bb894487cb071400d81c30042033c07e8417117a10641f2893c86c30d8402b437f8026006c0db808486c3039c147c01300361dc20d0c52b038a070c0d0808b034e0e4c371833304c20e7c463828e853b07140e191b523f207c4910428f8a66006c96c894b126e24f44a283fb1e31068602b81a1034e0e4a0d0c01300460d8414e81632615056e028839280af071400d8023038615ec02b839302b60b3c130813d027246bc0d0815f0d523a7a0d0c1c50386022c35282ad0f9646c4147914a82b7006c0118361026606843e5815d02b6039a0d0c1c903864c6a02bc57b038a071c00d8023038601443c482bf026613ec7e880630342147402b87a906fe0c34355823b01ba3a7a3d4c5390a56004c01085e9015e20c445a88a721b11e26028857b038a006c01181c90386022c15382ad0f520b3c18786a500ae469c03187890a3a13ec27b813c8f13004c01080af1062202a2bdc1c3038a15ec74f808b1f9a07140e1808b057e1f3239bc8bd122115ee0e280130036070c2bd9133228607cc0f8903b0f12452a2bdc807119d01860e181c5233e01848e491c10af6196439b48cf838645bc0a288d6900f201c46b83a5828a053c8c2428f83860ab4467828f00a20e9246bc81d122224ac0d686f71241233e0e2920103e248a2403c1c50386201c41388cf0d5604aa467c667051e07240e1888d119e212c40c86f7055e0c3c02b883e919f0afc0d683a4911b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f635e8ef908820c4433f849b093217342e0871f021e0b6433286dd0c060342207c065081e26cc242896e881f019423f848b12ed0fc603286f90de21bdc04a84bf06860d1c20789fd13ee135c144933d069616bc4ce88d5012e0fc4393440f80ca1be420781c51251103e03286f712590d4615f8351136a1a142b486b1021e1d942ff87930e2d0fc62078740818b019421e826107020b3c19883f10e1e26f444e88e31866267c062898c87e30fc44f8443d939227f44fb83d7851200242e685c1068b1a7434b8022843716bc14441ab809e4e0a0b2c41517e904662ff878c81f713fc07d819c8157087410d936e812b0254032c0651245025604a80ab10e2121443240ab812a21a428580ab10c21bc437c887f10ee1a6c13084fd0dca46bc18d885707ae214a055c1b5012a203c246848710da21c421280ab10fe078c3db886102321bdc43d411989ae19f477c85ea815702544078095091a21b437886e90879025604a853d035206bc3788941091a208a04ac53d012a272424681a910a102562b8853d0a66025405581191366121c0d488348233123423f857a8157500c05584fd0b82173434981ad0eb216240d992f70cba47ca055d4030d26157c05585a30aa902ae0d681b90eb20cc42c48610812b0c5c04a8ef50d2615cc05584e902de500c2d786930cce0d0c1a48345068e3f24284850b0eea49bc3cc87ad078e03840b080f9088e26342328507035615f204ac095062e15bc055854702c1025604a8343068a162a04ac09509be05940cf81a91df21a6c08c935708f1162e285926e812b13f421680948a6727f44e1847f0a6514f62b8853d284a27f42c584870a67275c29983f10df227c229ec571284a1bc429e458b835221322bec57d091a121c4e481e3136515f6428883503c611fc41d45718dee06bc48941ab835615c22bdc1a9107515ce44f847f113915c64a3847f128115be025845127ea1b522a3c3d50da914f60d789548a67275c0f1895487e31a6c27e806513ce0d141a394170aaa46bc4d488ed0a8e17b445484e5016e0fc4977819687cb180c2aa40c587ee0f92060c0c501820082283c94108cb1be437b89bd069e270a21ec8611f6621ea127c217049d019603281bb12250f9619183d6867f104c2884313828a40fa04dc3b7004501960db83130362207c04d81a700ca0cfc9e883e513390cfe189833e80cb0c4c209841700ca265a1f2c4130136261c2478489139221644ee409b8626026c19fc4cd099e257c247898c81371b5c1f2809b0dae0f94189843d0dd6141c299833f08c914ce2e9933d1ea61044962938a8a0f275c244898289c3194426ec67301f90cfe244833f13b911964be86ef130d10f64af8489131d0f961898413082e10f21c9c0470c2901961898065112d0c4e0d8831286c30e0c1c28523001a0dba189c3e5099a141c1c98877099205b41b084f9068a0d1c0db8511108a0fcc0d389a5114a0c7c27983d711d2504c2f683eb0f3e1cf4189872b0d72241c34489f087cb141c1c9897d036e26f4247884487330dbc42a439386c213e41c984170a22126c2aa869b0c0611dc239807725ed0e4e1c981b7073225bc4bb848310510e661cc848f091226ca1ccc835090220ea1c9c36109f213341cc437f8a6622421b0c3bd06fe0d841e885070726105c4fb439387260d841bf83bd07a3133428884a30cfa0a24706934d08ad0e4e0d383f30d760d841bf850706920d1c20b88a502de13d4387942505120c5443b85af1196132404b92b286c306dc0d3834306920d1c26e8393130e22b44fe8851135a05bc18f836103621ae41fa83d710f21ddc43f88f10e8a1e6c393872b07620f1c23288d487270e4c1e883f50dd626a21e8c3e507a21e6439d84dd06860d1c1e383c90b5e024c0d884e102da05bc42943e589ea0f92270c6bb06920d1c3b9874909c21bac45444e184ee1bac43d884d13521c9c39580b711a2242c87288ec87a31aec26e8349068e14f41e844dd8992131c0d8887a87a31aec1a483471152226426384f103621dd40b6885287271bac4c1437f834e137435d83210726227427a816f06920d1c0d881b710da20d4264877506fe1cec0a287e2872706c40db84e109ea0f44432848f07251386448848f10250f4617a816d09821aec2838349068e1dd439d8ea710520f4437584e089bb27244c3848f09b9151e18e831f1109150e132853f863a14aa29ec16f09ea1dd229cc36b20021594366453391ba0f5c4b345078362141c1de80648a0f069c44540658dea245c42e892d0a0e06dc032843b11e9019618f881f09920d0c1a3872b0a561d0431b80648a570bd415b91eb0e550f5e05b83d68a0f100c1fc896689c3270c247884c89bb06dc42844658126308c487417b866205ea21ec99d0dde265a219c4d10a21103e3cd83cc87cb13c444c43d7868a0d1c27992f1032d0f461a483470726211426480a10eea1f2440b4393836206dc407437f82de0d241a384970e9e06521b0c4f309ea26b219fc6ef13a10cf610c8f3286270d1c1a487728613171c01142c38626029495a429d80e64c12147d0e108790a2e03691c684fb0f44800422b8bae4b2a0fdc5d50ca1077635486e0839f073c6f786f31be9073e37686e71bd90726064825c838f071c0e48a0d020a2a820e4c0ff02062cf20e3cb0b14ce040467740098012) (ReplayFast.packedGroup 6 0x364244cc4910702225e6c286e91b0d22566d586e91b5122363748d36837308740dc4829833e29e4414888d11230f5c2468d8a911b20a46c886ed07023652414ca79070220a444583d7091a321a445cc910dda3232414c887105122262468d96910f0f5c970421b84361cd2414c38110522cd43768b38905329e41c088871052222439a82cb0b5e12341448da6911330743768c20910f36743768da090530c541c08a790e1e123441486ed1b5522160808ce29103216c54e487f9b221bb46ca487d98c616c4632487b8be6367243bd14103bf3a0c341802282d74a14949839124f105863099237248a48b4920839102d501260ef8049008a0582438cfc7011121b632a86510b321c6443686168d3b21c4001437380820dca2c9c69d0b25152687d8549047921ce0f493e90b0a1932307c5a30afe190c3074871a5ae47ec0fa924090db087459d440d88f211cc9ab842508190a5e14b823a90d3155c7ab47eb89324db223ad38308e91846020803d08a911d63f5861083db07b423a48658d66115a431cb4309162d7a42fc69710bd20ee7b382408f8f1f1c879820f1075218691683a920fd073e28281cf1be21ba46f9485f8d3a1a9c42f47c5895e1f1242fc7070d9d21768f3847290af086418393e12595214e7fe8151029e40ea412c523104912b625784ac90a312346ee4627a6961d54948862725291d563108633252505d60ba8754909b12342488de10dd2377a425ca890dd22a2a422caa90dd22a9a41fca590916294a41ec6f31aed20ee0fb906e8d3f0ca4183934900721a7c95f92bd1e1215b234fc329043202249a480190d3d198e1208563047512b6256866305d91f1621586630f8a008a415c18b1e9d0f1e1da84bb0efe20ac1e348399b261ba46ca483599d61ba4674483387660e9c84c483187ca0464011482f891637d20c6c3b5016e0632416c82d0df21bc437b8e54905b20b437486ed1b7520b66de86f31b7d20ae04992b89053369c2468a989047166401148218ca6194440fc59902192076341859b0d6d206e3838440903300b435b4817884a11cc03b9366902b344c7538a76897b12f425f8b368f6f109427e869b0f6e204e3ac8811a55a11ca25cc4bf09722cba096c47708e604b48f4480f9f761ef634e87bc901b478411f44c584321312405c5d50511201e02087f88fd7087412047af8d7e08643d747e782ba1ad23e3d08d240a07e491142838a46149c2928283264914d629a87c726b114d6297853526b11f9637b8e128fc314bc98646b389361aca2eec5dd0b96008a3e7c2af0d4e0a9a3e6c6ad05461ad23e4c321064a31ba216c7c91515103624d842d08191f2e248848d1bc11f2615b8cda8f8f0a0c3e247bd884a056c1a2836721691eee9b490b725811eb62ea92b48f57109426a84688f532edc3748bb48f4b181c4604797a5b61ba43768ad68f27043c30184448f1b15fc12e478b862a1c3a3c4c4c90a5501d603a82588eef187c5d747718596306219ec3150baa0cf41a6476b8c0e1e34a0b849903a61a6434a873701a22f923abcfc5021d1cde08793308e1b0c5c3498f53025619cc386471d9f8a061c5f0870d823a1a64998470b8dde2b3a384c69502391c1e2ed85c900451bfe37f86f90de2392a37fcdaf0dda36ca372c5f50f151b562c786a28d3f4afc141469185f6060223ec219060e4b2c11d856308fa3cf422c466b86aa0f222efc3210bbd15f62be8c3e8a4319ac290466f96c21bb45b2466d8cde1f9c336468f8dd63162032c0650e19148603285208cdb01943d5466b80ca1c22334c0650d1d197e3758cc28cbb1bd43758e4a8c531d1c98e8ab88987194c2cc87f285af03fc0808d0c8197130c3348f1c815b0cbc0b985d7061a08643b590e50fa60b5c05680fd019a032a312c10126c5187e1f88d988c37132c39545fd8dee2a522efc31d1985165e37986f71b5d162e3748ace8afb0734681457b98b21bb462a45738dd21bdc6d945719b621bc4726456f8dda39322a3c5471c9915a62798e228a8f1bcc725453d8dda1ba47244533816200e2284c5af1155141e34c849e87e313cc1f8440f8b6e22aa1f8c5f5016e4c74977878a86ff139c1fb8139876a03ce98e80b70bf64f2203ac0f300ea04e21a4c587270611021a3c58d07e10d0e2158022818b0c5413d836b2002159436740958d621ad432886730b320342032c37f1266025403286e9125902560628fb306fe0d0c3a280951392141c0324095812a019425f816d06920d1c35d84e7092d0d0e0628fb306fe025403284bf0686272437689bd2666263439388c50b7a23fc39581b510690d0e062837f012a01947a78343121e110415e8ef90cfe136c4ce872711aa3f142e4847f0d620d144ee4343812a3d3c03284bf02da0d0c1a483470d76139c37687750f32103c48384411df216bc26d89970a160f1a207c09500ca12fc1a3834909ce05b435d87750f323d3c0628fb306864ccc285840f091a14241e385af088206d440d4509905e119447d40c5818a244a1f8d2d9071601cc0a3437f818a019448981e3123e121c0da881e818b019437886f9018a24cc494831d063e222c01888d8818b019437c86f10dee0fc4062837f0a0f122c4c344659d06110433f82bf01a2111e34e86b086ff0fc403286f70de21be4062826106620e04032850b09160dfa1f8c3f1081d)) (q (ReplayFast.packedGroup 6 0x307a034c065035a06943d2840101d62a7437b806915b503ae0d680650802069437880ea8803067c0d287a50802108c21a86f7114a1e9403444359b422ce439a848d0b5e16dc6d582891b7d108e21186f1110d108e37486f109223612200c32f01923b5409881a50f4a108c21a86f7080231941eb84b0886b1e942008c2088470cbc0648ed50262069437886e90802307c1eb848d182d100610c8088878f16d46dd43578d7a13fc0b9842509ae19f425a85eb08a64b442b085a50bc90196032883f14490c9e13881cd237501960d6941f107e0194545406987ae1f2a032c83f0dda2a1c378883f035a01a403280eb910e216a032c401035a01e437481af064e01941858fb31f6e03ac3a4873d0e4e284c2458a0c81d70c2c97989e304ee047c05880eb0b9a17041a284790d664da436887ed0d561a72075d40f26f61a9c359406589d21ba40d68329064e12ec0d786bb02de117c4248a1b157a025c39383b50e6a1cec3a087750b5e1d1c3ce879b13c609dc3bf884500b603ac05880b5086a0e3c1ab83eb00ca17b4211864d04be195c2cc859b0b750c9e5248fb310bd04963938a0880d301a419e885a80d3086437484e909760ca40d78069060e1ed450d8abd00f20fdc53a84ad024a1cec3cc8f4f0d224bec1e38ac7012603e41a9847d10ae115435393570d65049619387471006278c13b811f01624d2401c85ed26d2049436d48db88564bd246cc8d918421be463148d98de21bb460e48d791961bdc5b6483d8dda20f2467cb790b6e2f6a41fc1ad283e233c41f88d70de21bdc45294250f95235e46b942525c1235e248889682e31be40b848d58dda34e2469c0c3018e0082468c0a50f59233e41f8728919b233437886f917b923365d986ed176d1ea63d486f10dee2f7a465cb370dd22ce2396c5b50e5920fe41f88799f6612442468d3e907f20fc2488d468f6b0c2c979832904320d342ea88791e651ece06687b30b5e176c01587b50fa60184063803290f317543d9483f8dd221e2273c24720e906b60d681e3035a232c7d984e7107d232e2738c7f09ce1ba463e48c98b6a4ed245bc5b71ca922d639380971db1139e0d684e710f222d23afc727012e1d043af941c916b06b40f184e7151521e60f184911a910d76274835c89cf139c0d688b514fa3ecc43c48b58dd2139c55984911b95228e39d8f4e90bf29042458a3a89cf06b445a8fb309ce069442f88a3080310041fb8a9e914729fc09c8a2490bf12442468bb906fe373a109c30b069a17542de821305b63cca109c34d0ce6084c24c849b1f8a16f418583411f12217c10e84731146162401148b5916a1ba45d2837f1abd0b263ce874702de0ed41f5837508e611e420d811f0eea0b240ca47c38ba21f0a2a2c8b70a8a44341249106918f16c42da8b7a91670c2c33f84410b7a0d8c15e82d91dbd228e1098e930936126442e86b2907f22cc41f47cb8f96228a428c50515a2124442841ed83da11ca462cb55263a2b9a453c8a715b123065088727147d22f65a88b030bf62daa45bd2452432091c88e48b5834a06b243cc4911b851f9637c87e490bf0c5442f47558d7221e231cc6390ea91e4e2968792915b20b472947ad862a1eb219ec5bd06792056132852a8a430c74190831f171110b618e831f170906b621681ad1a760fec6a5442d835a10041fb8d3c880b03fc9b143ff87fe36441fb8d9c87ff0ffc2028d88835b06b429086f718fa148437c86f1035a205429086f9035a10b42828261059e1c3c45688b3891a31d2456c8ad14b9148663781ad885a06b437886f70a4222cc56d86f70de22292459c5210dee13f45d2869b1aa606346af45218df2148437886f9116622d41eb87ca916b1bc437c88b307ae228a459cad91c2a229c33e878b05121a4c63185af115f22ac5b5452189fa148434d8261059e1c3c45788b307ca10f40739083091a355c98e818d0e922d147c58cf891670984167870f0d3613f42468e01031a3872457c261059e1c3c34d84fd115e0f9421e80e711662ab40c68ab69167122c54f931d031a1d245078f8514d122be34d84fd1562063455d45218a0a22b45d141ad885a06b429088b30f52222441c849106fe361a448c88d1a7122266d086e91b3d148621681ad11661484448887e8a4310b445788b3035a22d429083170e1e0dfc44448b59b2a36841f88dbd07ae423a459c8af1a561a6c27e818d1a5922be2168b96835b2a3c51381ad10b62a7427e869b115d06b65138a8f035a2a741bf8a90835b289c39486932806157c0d68a9907e22a420d6c4fd023206b4457c18d15211486216872886b7029426c435986b60d6429048ad87ca039c0de482981ca02940de44e589ca13a45d5442d905210b41c088a98dee1bc46bb48a5892237d2216c82907021bc437c842d102b298466583d7091a32ea216c8290df21bc41c0842d156a38541eb848d1c0910b64148381033e12ec37c86f1102a10b418e8b55157e311c13288ab0a5616bc2208d0a885b10b410d83d7164e12ec18e84b10e6a09942d7852b091a1104689421b96d6318c10d88a6885b0c7450e8a4b0e6a09942d78553088210b240ac6f10f161f2c452472b8e562052453c48d1c8522963c588a39592122c55448a194661c9c50248999132323a336c6590cd9227e246889491331ba464848299052226453c489d8de6) (ReplayFast.packedGroup 6 0x65e21d8a69147a02d61798f4f0e7a1df4137878680b7069c20b879500b628e4513816f016a2a6c26385b70362282c39380970e821d1473b879b06a62a4205ac795153a069c51384f502de1aec20b84d10362282c4478727152a1d141e88a9116ea2a4a02dc79500b6292c05a86eb149101fe03f8382816b016c0d88a03082e134421d888f146a290c05a83d1148102d63ca8a4b034e287c27a816f0d7610747a787450a2628fa02dc1b1032e0f3437583210d76069c50d8849145e05b42648727012e13d439d87410e8a1d1c401879b13c609dc08f805b0872126c24c84cd158e2af428983b5016a1074210841f159a11dc34686db0bf217dc1f383588873069c51784f5143613240b686bb111e2b3455e83b508c2125a1e6c1b1032e0c840d384d10876223c1e68a011176288a1e6c43b06421aec20b816f09ea282426487270e8a22ec5358a6f076a0f4424b841d14d9065e0d384170f2a2874518816d09921c9c04b87410e8a1e6c400819715b616dc38d8abf06a7199c1da84f3079a1d541a984391c1a1d320cbc795143a1c9c39d8747034e28c418f841709a22afc27981970162141c45d8a768a0f0c4436892cf0d0e19e407e80d10ca6161412e445d8dd62aca1e4c6030a0d0bc654282f1034e29f452781b1079206c451b85b7115628221e4ca390792289a178ca85034e2a140178a890e4a06c41788a8f147a29545148ab504ca183a1fccf4f056a47aa178c43b05e2289c50f8a31140228845118521042e099422e42f188760bc45288a33140a293418f88ba85e310ec1788a7714ca28d4132801b14d50bc61fc826905e20c8c15a833b0ef61df43a3873d263a2302392c4170131183e00d8aaa88bb1aec09343f994720f2650587270e761d1c98e8a9086b30d641e443c3812e3b1c39341278992025c09385528693062c3934243899216d404b87272722090a092c6e3235e05cc74b845d069100be54281bb11f600bc5438125078628e45478a51059606c450543c394fa28dc09281b104e60f0c165821714223b2c0d38a00878716d452b8a0507862282092c125151e28e42da81b11416132439380970e821e6c1218a90824b29f40d8812504e628da092ca37034e289417984d1063e049419d82b307f250541988609234e043c33d88750d6d0fe62da86ef143a132439380970e821e6c1218abe824b1df439e812487871d042648097076a0fe49b2402f91f60f0c0178a9914ba0c74134843b27e619f45398ac5056a0bc419d877d0e7a3d3c47a45f3834e28c2017c02f14f90f0e54388fb062a05ec0178a8f0dde2ad2135d277075242aa017c8fb11fa00ba0b0c0670ef100be26883150e1e4b3c368855f06d60f0c268818704d613440c38315259e241c201802f01ae058430785850a8a24020b0c4d1030e241c01781610a2105ae5058a93020a29920b0c4f70e4a4f640b0862b02d509ae0718613120e1e342c1826b120217cc919838f24791e363c6862b0c7a42c41d4927c8f1b24042f9924b074e48ca1e1c4d1030e0c54387843b259e1b442af82191d361e344838403005e035c06e823b2632219c1e1825d03421ad203fc5890f6209740638384805f2184315802f0afe160c03f9278805f218431e862b005e16249494907951a1bbc554478d81c6036c53d8905005e16143c6402f805e019c31e8109214524162c48903a6d20972480ca510dde29822f9c5f50be62afa135c26b04ea294247fc00d019d23f647d831509a221040bd8a4f14fe0fc451248fb950a06ec47cca8914f21bd454348f78aba0aba47ac1b1143123ce34d849e91e3069c51348ef91de1b9c3778a9a91df2a643758ad691db166c01148eb96561be45a447e59b1a1be4703421b8fca086a474c8e9161a040c5a248e981fe040467c446384164e0423148e78df2238e37b8d7291c3335c63d88151815237663d88ab181522d637c8d66913b0adc178833a8b4b04641a5834d1f8a1d5c24c85a4910f051c06d865490f30adc3eb486da54e1f5e179831d0fad217e59a86f3166d20fe39a8e248f3b1bcc69b4799a5d22eca2cbc5971b61151e5e986f317a914f629e85468ebf0bfc2db875e8eff0c0c2db821711691dd61838ec28e3f019424384911a81195ea0592a10ca918c60e685eb857244d229ac5731b6107ee1a68673067a16f41a584a109320c542ea86bd03f619546558f8910da15fc16d80110a6917965c2827316dd16ee1368af480eb0ccc03a81468b4b19cc36e84bb8c06008a258c11b0ba2166c32a80e10f8512b67f38e4085af0b5c587810316ad070e18686bf0cfe11047e285c90e3d018635f8331019a0864186821127ce030c0e1806128b218c223ec2f305e22ffa22ac7351c51114e7d98d10880335a43798d66835b3ecc659406986fe3662032c065035a507c200806500d234aa21ac321063e2f12200c6f11aa9086e44e8d9280d301940f18d5500ca01a43768d5080d3019453e81ad00ca01a43d284911b9901a603286e910f2354a032c06500d2086c20083810847108c37c86ed1539108e56c86f115310d5e1c088ac843701940d6832f01923b54098812f033e10040348505283e22b421188d906ae10d410d86f90b6a368439a8b388437086c71744358de21bb42468da688474b7c0308315257e14a2200c1a500c903ae0758c210dee3192075c6f10dd2))) (q (q (ReplayFast.packedGroup 6 0x41e0248e111a42331c7288bd9063a09b40cf878916cd03ce264826d0a550126019827b005e06d401981070b7a34cc0198107067a00bc0938033020e0cf402484f501e633f46348d0506b233c2079c033020e0cf4405802f035203cc5a38ca50be637fa093c1a317622efc0798b8e809300cc02485a5020d01260248126820f00cc13d8106824f2b540da8db8820f00bc0da8460809300cc13d8337006611842de833d0b4a34840798e108067041c01983111866302401981071166353c024803306221c3c6508d331ac22c840938eaa809300bc0da80491a6500ce0838033036a04d460d84a7069e4cf421c8182826b041c01981b506a6339c09a8439023231a4690826f1a0a006c3434135806606d4673813f026a33f21a9c353020e00cc99e845c86a7041c01981b509c20d4c1a784391a6606d43e48b2104de0fe46b042eb856a0baa1a9c033036a06a428c8da51b1e2ccc21093b30e821e6c6c083531b35146601981a909c206d409f8135064237fc05a8b4689c3041c2538d710233136c2e986cd0ce630cc1678f530232043c75d8022894f00cc22ec1b51a6600cc0da813f009304d46a740339812041c01993331a9e3ecc6b0804916421c9c093c0970e821e6c6ad83531a8501260d7803398123354699845d0092041c27083d7038a4cf438782890cfa0b4416782d30b9a3df45908d651ae2353c27686bb0e4e049c39d80c9094e200c01985ed1cb24d12270c049150a0b0415b811716b209bc8a5445d809206f2068c5c10b9a03441a288da824f31e46a7821704ca049a024cc0919aa34cc083834f005e012415b82c105d510e626d85d3082a3d4c27086cc862f09941fc418397f22fac5798c4b063a19aa09cc4f50271041e6b68183034a041a0c1c183036a041e0838d328467489495091b0830730240c1831700f20c5c6508ef909b608ca18bc18306160c5c7d981af1f6e045c66a8b591fdd0c5e1858a71035e285c7d98ac3022e3edc61342338872353a0c1c1bd020e2a5c18b870f1b4a123c6c041079ada30247a08107030606246a741079e821174083860f08ba136c083850102e608cc09f82730a321af41c08167235e1b8c7a981170b0e043c9c183b70d9a1a9c227814701ae214a307c3111dd9041e119813f0a32041a278c10f0d5d08ce2788233150911c67a9870f0cfa0a2416882cf08e2171c08780230dbe15fc356460b89ea391a278c4f11e81182618f83f889e30cdc230818909e115a6277856883130cc47a9860902560b44305811d0312008a305c67308e11826296860b0e6d14666048f41033e2e8422e870d09e331e42358d5a88bb353c0c1cd6d18123d0413981831642090c6ad443988722c820c1c337077a1184650819f1fe61f742aa8ba103061d1c3bd889d19a9060e28c8d6480930c5c26f9409009103ce09a8461005e1e2c2d280f3030608ce0d18ba083071e441198183196a386c6ed83598bf60ed41ac41839e9e060c63c4233998e38fc4158e2a81e716940d48b01167e2d9c5a783f5076a19945a784f101e5060e0c58d5a826b11840178135030630241198687057e19fc22088830b9a0b64170827f01a203f4757825a846711743b587270e761d1c6b88277016208cc79d84411106173416c85f985c209fc019423388ba1dac7be905e83073024230813503061dac7be88ba83071174017413598f2302401784610bf2117417a84c902da182436586bb063a099410b80970c1e0afc22085af04661d6c3b082790e26060c09a460f88ba09940bc831d0c1d1b2e62f8d2103522d9c2848440879b0ed41e645f998120a1418e802f04ca17e422e468783462e3a335c26907f119960d18ae08c1318245f58665087a31a2332c1a916021f6445d460998121f640d482650c1210f4307c5f9162118261328285164217e679d85528bef21b498e45f3905637da230cd4f1a661184289c6ef1ad90fe617a83f88a0f11e435981b3259d125e05b86e488c334cc23084971ad913ae34d812d0aa9125e37a8d6e88c300bc22e8d711ada00bc0d18ba108c2125c260c3310e3a1264a0986e10c121d5a24bcd5b07e231e2230cd6d1ab6090c604445d83522c82223ce830cfe0afc223881a887330241658c78886b126c2e487070d961d5c33244219836025c599424f8bf602dc12743cd89d650621a9c4c1076a0fd433542cd8c0e074c34c87f2832f04643ab91ae810305b49d9841d010100be01781bb1509016e166931c805f2a14017805b032e29e41a986eb0799107e15a8a62879b1e5454543c9899a115a0cbc19714f90bc62cd85d10ca9065e542802f00b60bc44788197153a294427a8a91076a17ec3a883f51519065e47880a1153606c45058303082e29441e48a91079a16bc2e885c5021a043c0cb82d9234d0bc6542802f00b60bc4050841b8dd62a22179c6eb14bd0bc620b82f10be60bcc1e642f1882e2a2c1e682f1149d0f9e3a78754879b0f2432886550bfe166c0878023234e0b3c16d883b0cee254424d93d085e30d4c2e885c5021e0bc424f435987ea1d421a9c0a115110bce2e8811b14490bc617b8a8b0b8a17442d786bf09f20f240879359021a0b6453f8197898e1ae40b783b509e64c743a487fb0ee61b2420d86670cc9016e542802f05e21e5402d8a8f156a117402d8a8f0f2a069c21a84170362283c0cb83d11559) (ReplayFast.packedGroup 6 0x10d674183e50aaa02742ff80230b36105432a43358302001c2df8b9705db1bdc5d242dd85b60b3c9e541df9d061a6c1f285550bfe077c011859b0d59086e30b857f0ca9060623080070b2e060437f8daf0dee39240a0844119421f942d78b611156315421a82bf0e3e2b2a0c0c61f00ca16b40c0882d043615542f682dd0dee0d7471642dd86ba36720c0c61f00ca16b419182bf1d061af4188867f1df2110422382dd0d261adc25084b70b5e013c19a88d90aae008c10b85a705da09e40c086f1115e38520c0c16f1b2236f459a80970d760bfc3a181808b5b0afc466866b0b59187e0a088e31a6916b63cc86f717b5165e37c85ad0b2e2ebc0a0861f0fc916b637986f90b5a019433c868b04360fc46cf468b80ca0afc37686f90cfe111c16e8693184221fc1658b388cf30afc3cc88cd0cd719fc16e45ad8de61be40a08d368b0f39042468ad6893b1274136826516f112765d9826716e111866338461036a16b2230c4610dee31ba230c5ad08c231f415f85bd086a127444544358cfe3be40e184411f8a126416c85c9086a043c357857f0db911862d6866b0d12323c23083510b0d19ae3358c7d0d1610f434f86f10cf11a7e643848b19011a2e22085af062219fc36884db18de1be458188dd194d19e665d848b193d19ae0d485ac88c3118464745ad98ce293c2d6866b06f61ba463f466b86a631f22d6c66b0b5a2942335c66b0e3e05042c388988cd719ac63786f7087a31f2335c66b06a61182335c6790cd517ce20a85f28d0f2ba41398b028cf332340a086f3191d19ae38f8a50820f1c7c5394007834a001c0838cce8ccb34943748d228c1f022c88181fe89ff1bb458a44b199ee1ba467a447594ee1ba453a40078346001a0d5c347263e1e9a003c007020e069453c871f035612c423a41ab834a06ac27f879d1a6903060a381eb0181154e0718f2689ff145438f44e195361bcc54c40078346001a262c5fb10f5042e41684db0215129e23f84851af9001e0838007034a129c0cf8a0a894f1c7c0cf8141119511ce2fa8da0846b11fc5094007820e05b425f80070d12069477c844109b616bc032871f151e146411a8a95153a2a4c2de841d0d7628e404b8a9107ee1f02003c1a51102069438f888d034a36fc2438573113e13fc0b984730d860edc003432b86560d8a0cbc48708fe2b22083c107032e13140d18197020e293438f8515032e041c25341978346065a20fc6f91c9d065e08384e10c1e1be437b86650e3e29a4539819f140e0c740cb8a3504ca107c2a946658e3e29d2307c4e1063a041c307819f09b61be44208119162629cc25f88e08c1f138408386f90dee145469144e1820e1384332871f0c1d199627081070df21bc437b8d25162a19861a78d268c1f067c50344e1820e138438f86f114ed138617a84bf063a041c37c86f10dee349453b8d27267a09ec3958bff0e7a099427045f38152175c87a88368b5b1bc453085ad0df229722d6c43d0dee297a230c6f908c1042e77c882c81eb07ac08580f522ed161e37886f7199911d6054830d235e1b8c2c384748a0309949a841078a0216b408385ad035710f4188867f0d9e1b8c77681aa8b5b16b447345bb8df21bdc56b45b984ca16ea2d6c1a30dee14542a6c71f1511145620a811b0b36173c32a45018a2a140228cc71f084514560d183370de214541a984228a2b0c44619871f07a5144e18685d7082a4f2c2498655043a166430b447389fe1a1440784250f7a1ab409892fd08e514060d184de89c31df415d833a89bf1bc437b88a515b5131637c8c6a893b1be424e44a78de231b224ec6f11995118637b8cc888bb1bc437b8d268817122c56343d3887a32842de8141088229845258a1d0a122ad21a9cef909b61c7a17ec4150152175c3c7883684d70c7c2054237899614aa0ccc323033108ce20a8fea8447502c950864c842708cc8d8859522064a7c0ff4201840243c20c7c2fd0d721fec0c7409b87b64c241b3809a83f707ec419826a83f70e841d683af21350796855839b214106e6025836e830707345bb41358f062bfc345412796ee07345c74045801e23fa019c03304f60112092c125029e05448234125a2b2053484940d581da4d02022c0d5034a00cc06a80450b7a3d1c083c5bd0249037e4139125029240ea06ac04500660c5435e80d501be086477f83290f65035601980df0432041c09340639d2e08642ea87ad069a0d2c33c849d01fa16b4326865100c6161406a825c820f029426f88430d25037e02280330b7a060a062c2db037101262c38022808b3354024804500661ed40d28fb3098206bc6b88b21174235847a78f750e761a7c3a383d2809300cc02281af066e012409f8fb3022e3f140d281830b4a084c0fd813712b6031406f8b5919a9037e2ea8619062a088c3629125225a44a437d854d10121f542dc85150b420f1489790bd1f1221cc1cf823701be007489040f3801a044a022cd33006603cc024813f020e23440de87ad03ca011410c817301920cbc43884c4820f03cc01984c11e8503ce6998cd5009200cc079880b1ac2123c6a140f386a61f640248033026a03cc1ac8513020d03ce0798b8286b30c5435e83330a0246bc3ab85c9043a1984069824081e72f5c57080f3177d04d609a8353833e060e5d08c791ada353c1f88d5a826b0644093d1730091)) (q (ReplayFast.packedGroup 6 0x87e1478002842b13a411641d38b6e0f1a0e4c5b31c2d070e2308f4f190d06ae20a860703a61a541fd419d839a2c520b9c607282e128c24c87370b3650e4326416987e230520aacadd16e22ecc5d482cb16fd051e30387f70122155c39b4131893a179208ec6e304ae168c144410b9906323464280970e5903362dc8686819321f461e40ad982e11fc60c40918c0e1942031cd8d08fe362a030c7530c99010e0e78043012201e4056806100c60582056c42306a6027e19881c28123010c14281cf01221c7c186821927960084085409180860a140e7809f0e3d008635f8331019a0c34054802125c61eba010c30d043202a404884e10482198c0568020813f0c3410c83291dfe02a497182968087010c04f871f050a073c03c80c90ed629e437b8a88822317f456640fb945e1bdc51340c980861c7c14281cf00f229e43788a8a81832b3c3788a948087027c0a08285039e01e402180c102c1010e04f85bf050a073c02182390182032408886f70de2391424180fa82230a140e78079047203042df80c9112a120c29a40c98b7e117c45480790b7e032207dc5bf01823932064c88d1a721e9469840c39aee1e946b440c18662181c46f841507f5027e04f80c30e3e03041a940c3813e0a140e78043018220b411c941f21721bcc20340c1835e010e14281cf008601e4394409f850a073c188867f013e050436786930b5e1c7c0608ab1148e286439a8aba81831c7c37c8a8f1472282c1df8a90813f0c4428b4091843e030c1dc809f012102b606385f880eb4a8c3064043850a073c021807900ea00c4056833d0e3e058203ac043050a073c0b98285039e010c03c832f0a32070c38f8352808701d43448285039e010c01881a502c21a2424880b9912e1bdc3788df480870a140e781a5019201d43448685065e14141a98357105a1c7c08880c10dc6237c08e81ab06ce1a2441691af005a030428283570d0a4e9c34080f508b2010c14f80671d3e121c614826f1afd01d614281cf065e03240d280b900ca01d4018871f02c20c44650867f0da2110424c85cd033a17e40aa4075834a03240cf8065065e1c7c1a98423062211040a386e3235e237c08e80750ac621ac99087ce81730a140e78281028206940cf803101d60584064832f01723c0404488b91e62037c137889e817303240cf8281082a03ec1f38031065e0ab40ce845b0192067c140803101f610541f381310172085408a8f3102d207243f083fa82d30f9c12984a10b361aa40b444a18a161a7222dc4a50932028c25042ad90d64c8405c821482630f9c018832f026202240068f3101720ab21f3c6830cee03f41fd40fb882a032474180fb07f6028c30280e5013a154a140c141034a14141a983571bb1076e46b86f11195058642d8a9d0dee2b6a084c8890dee1bc471840b9a346076c1e986ac80cf058403381090171044626a8369022221ac791845a82d30a0407e413185c20b4c4ef85291dbe1c5c284412f890e144a07dc0c9065e3b54098812f01f605a41f34547a1d22392294cf2f1e190556435815503b60aba289c47f090a2a82284c7eb033912a601f872e80eb0b8403a417381920cbc0b98219061a12a405487d30a51138610c830d28b11286072804107b106ae03b81aa87cf087c9e6437987ce06620e7c1cf06f2128426f88b31095137e54386ed151512861bd81ce87a7149c29186a2871335cc3748d74839f073c1bc83890dee1bc41e98a88871329e41bcc4870189073e06281cf090e0d4e2dd84e0839f001c2828388818b03140da80c5039e0d4c1bc88b306f60d8c16e871f0b162b321bcc0c5036a0d4c0e780c508c2001c1bc837b081735a43748d6a86f34ccc250871f09be290c0d78a150e4e18a439d435388c2001c06281cf06a606d4205837908160dec284440b8816144c1de871f15960fc455c451384f612821a9c461018a073c1a981b5077a1c7c5658a43059606bc50a4353818a06d41a945098de615ba1a9c00708c203140e7840b06a60de4379850918ad0de61828e490dd20de4725450988d61bcc713435382820d4c55744b796c22bc42358b4c8817102c0da84de881705042a341cf839e06d406241cf818a073c0f18065096e0194999884d0f962114374840a896f135421282bd0d0a1fd428987172731073e03281e3096e12442848689039d142625b81410a121bcc37488a68a1322943768586896f05043cb443784c60b8a1fdc6510ca606062cc809c818b11840c080c507f610dc25b85090b2e1bdc6b44597862219fc2de843d0d9e16bc2cb86f118b1165e45586f116c914260d4871f0b5a28542cb83110cfe16f43678509148516b665085978dee2b3226fc71f145512de0c080c507f610dc25b86f71c1112de21e86f11c15128638f8aae886f10d42508db10ae60d4421b44a18d1210de6d1848b1afd10d638f8a9487f703140c08461000e019423281df11520fec03281df08ca50a43d4816f03521d94465889511120ed41bf931d1b7e1d2439e8705086e1d9a1fdc06503be11941fd86f70de2385a1fdc06503be119441c40c5818a34c437b81411ad10cd61fd8d7e818b0cd40c08461086a1bdc2df80c50a2612dc3d584de818b16fc06284a0886b16fc21a8890818b0c349e580a90f86031225bc6f10dee16fc250882f1c8912862aa85ed181a111e13282e31abd) (q (ReplayFast.packedGroup 6 0x1941c0855505fa17b408386f705da30342238c7c820f2e5c6968c01086e31ba068c0630012031408882531a621bdc15b8cc11c120bf462b8e270fae1dec3be87470e7a4c742178bd5033e2d8a031c009018a018c2308007035203442d28119015a2fdc67d8d03161e0d245c640d180120314031846109aa034419185550bda333c37b8d09016e4c741ae874b1a021d8c1de850117f9034667286f71a31018e00481a30352018c2d28119038a420c0568b9f163e034439d874718ee4c746ac40d19e9e1a4462480971bf902b61f2826105b20b3c14780d11f8220c2031c1a90346018c37b80ad09fa1a6c2aa85ed0f6e041c1de8ba518fa042c6af931d0e921cf47a782e5189d042e57b82e516a5041e37b8b5d021613a46af8107160a32a465c83f70592228a085cbcd09162ef2083d31d06ba1d245a58f851c0502b603186f7001235a2031c1a90346002469885550bda1edc03183bd172e31bc696931d0e921cf421b8aed1e9e305a031c009034606a469885550f6e17b4272869b09fa12f40318d2d015a2cac641882b1b1502b61fb835d05922bf439d81c280c72eb42458ba68013018c0e781b5015a002410d86ed032d018e03181cf034a0ca41b181b5015a00240b8816302ce041c085827b0339058e00481cf034a06d4056816304373ecc243879682c70f3c6b18ba31e9e1cec26f81631ae9073e0568009039e1be41e841cf801202b41e886f11ae902b603181cf015a086c7d981890941086e00481cf04361bcc2438a888437121c54341cf836a02b603181cf015a1be42348189098234b46958243180102b603181cf001211a405684c103120a242d78c0b1aba1cd46a841cf80c600240b881cf0df21bcc16a821b164a3ecc0c482390469086e505821b031208e216ac1b5039e1be40b88b16839f00241e7419d94e634942298b9108c62fea0b3c4ff162504be08b8a1d16be067408185ea8217199437986ed1a4d018e08581cf00c6121c53140638216018c2438a4e80c7018c08581671f6604ba0b3c10b02ce00240b8837d0de62a2459282d517490df62718ba3079e2a1c6b98323024610120b3c1a500c5042e0da806380c6042c37c8520823b1be4282811d09a5042e03181cf08d200240b8810b0de20f3c25f81670a32332c211841f04f60c7440a88d886bf10b451681310a55059e056872902ce08e4543410b80c600242438a9880c7018c08586f100120d5e37c8d7486a70b945fd417f9c3a0b9462641558df22c0c5a88ae306ba23ac13d80cd05c62bd2085c4690012042c26b84710f1619f4144870f009e0b3c9c192ed09464d7a085c0630df20024056c47f1ac5018e1a986ed00c600242348c91034623346d083f108d621fc13d88d880c70d4c234800902e20d7c25f81a300c6135c238878b0cfa0a243878155009e0b3c177938325da128c22b80f902fe1d043cd8c01021611ac696406388be0f9c23f8357015a321c1f8827b00c502b622f847f015a0d5c2358c8686bf05c457e835308d2002459681a315ba0fc423588eb04f62bb21a9c0091a690666596849725de0662197c505115a0cbc37c879c865f101c6b9421b90be1be437b8b6883bb0c1c20a93cb0152175c1af821d17ea19541a081dd04350b5625f837c851b073413182fe82c71d1c1054009801206d424381628173027405c4163890a29ea05cc6510caa02062ff88ec801302e41a9870f05a60b3c144867d10164cf426b832f0de2020422f8009087a058c322864926be0a3421382b30daa096c96a84851862417c6e6416381020d4c05c84d7267a0a2433e85cd0e1e002416a85c10d7a117c9af84a30956109c0b18cab0b32194a21ec6f102e22c9a1dfcac91a2614fc65d4353865e1bc4040848508fe37820b5c16b015e2212197c4a701720a242d7933d09ae0d2c0b8845f077e12141978c110e6a0d4a1dfc485165103ee22e88348173020424280b8815f03fc0818b2e8103142404081710e610206284817101f6138c3b5811904720efc2708a25087a071408b81190b4a117c08d85cd0b36221c3dc886b015e29fc53e8a371502025c04081051d41138611c8a0881f7138437b850902e2145c0e784d50a2612fc29482fd0a2a03ec5c3854316f514a627085090dee1532289ca1b0a262b92290c485090e2a3228bc031035608e407d44d5800e1352289c5150471142623481710ed6169408c81c50a1211fc2898d5708fe30146a6834918e9144e23f8b1c8a1311a40e281a308fe2e72270c469038a129a1a3c347235d0ef620a83bd0be511ce19884e088d311cc23444e182e6088416644d597161bdc5c94171835e05c21f3c47f175905c626a817107ce06a422f8505284a134a26ac3e7284a0f9c0d4834f094308e428943e787ce11ce37b84851a8d11a62428d2888b71a6475d43e7890e06bc0d48a7887a3235469a43c78dee1bc4330841e833b067457c43c385e2046a1dfc1cf000e288a1dec4d50152175c17e9309095611a21dcc4c508e50d5e6cc847f1b2d0d4e6bd84851b310cbe6bc84851b190c460d18520843710542eb821b092504760e2811c85ff0bfc1e142cb89e61d42156d33d07a108ce17e8232853f13a4305429789d215a2147c69711b50a06291879284af118463441cf850a073a021c2850085031614280c484a70ef438f4239827e1c7a116c3151f11) (ReplayFast.packedGroup 6 0x19dc411406582de0de2031c6b50d6e159c08740438d361ad200dc5550bfe0f9427e859b068613aa004c0d70165001e021800700363ecc004806310a21bb43e540438012018c41e83888013018c0038009036a0194999804300d211d424884b080d3001c0da80430012019411982fd2666018c0348c0d0dd2303a034c007036a002408580648013018c003800900d214f41858fb30036010c05680a7047206bc26d866f05ae1b4421786670e7e1dbc13d857b05f2073415c8294815b345c3768d1a814f2b3c3768aca80d3001c00481b500d24ccc7d982391582122c55140698012102c031c0070012078c03181af003601a4053830b034a06240a0827b0da616bc0568d1717ee11845c6846b1a0502b605681ad091a296a056c0ad180e098c10b82fb039a08bc3b08713085e2a0a056c4b715bd029e004800703c61004034c00700c60cb40f18009050210540d281ab06c602e417e8695088a17b463b8c07042e098c5cf82871ab1018e00d800703c60024083401b836a001e034800700361bc41ab401b80d21be400d8063000e0024a0f8555070203142f680a708c22e44683835d19fe09ec1a940a780c6006c13082cf0e1e15542f68381283e01a437c8007015a09ec05a80a7097e0d7c0608f4f0e761db46ae40c182fe32da053c0b5000e018c034801b070202b42aa8261059e04ac2c485ed0012507c062869b09fa029c0aa40b580c6006c056855504c20b3c095857f0b121a6c3f38478815b018c00d8261059e1c3c03486f9000e507c1c0842d0aaa17b403281a9013e047c0aa80ad042a380465b835d1c3902b63878bcb09162eea034c00707a201a400d8009283e03146674069800e0f44142801b00c6507c2aa838109fa1a6c13082cf0e1e01a4032812b0b12029c25c8b1702d64bec39d8747172e31bc98e8d2c814f029c206406980360984167869b00c6155404f8069025615fc3f340698036018c04f811f04c20b3c387831b0702507c00381a907fe01a405a80ad1b1608545d440b596fe085464340ad813e047c13082cf0e1e0c6c34d84fd07022e5c10a818d1b2d01a627288eb00d22bf204fc26105b20a3c167869b0aaa141c359867b0da101a656e81991669006e031800700121bfc034801b0df2345c0628ca10882050404f8b610b5e1f9441f8c5480d300240038285116a002400386ff00c636bc034818904f632246cc8c190bea099c056811d05c62eba056c189191236bc1338d990bea0b8c0d18bae80d3001c0048daf0dfe018c3f2843503522cc40348c89098236641218c1880d32cc43b883590eed018e197800780c6001c03486f1015a10e405a80c107ae01942328d13091633da060c0b500c6001c056843904720cf403486f10012030468d8e0b18b206a42208b650b5e115205ac007015a0cf421c80690de2018c06183d700ca06a443180d1016a31442458c3081a338142458dcc8187018c00380ad087208e419e80690de200240608e0b18b206a45b280b584de22ec0e682c705fd02b600480690dee1bc4061800680d3034400d83d71a5e122c694401b801234c2003c06300120314034810900ca0bf400d86f10dee001c2308bf1199a29841eb834f0f7e0adc65d8b070cce0a4c16280b4800f018c00480c500d2042403282fd00361bc423e80ad01d6001c53b8b9501f62ffc58a83d704ca12fc1df8d0b03163a9a075c0ad00360c743788009018a01a4084806505fa018c07583d70f7e4dc413482c1025e12fc2958a8a81d70c740b080eb0222076a056c01b063a018c00480c500d2042403282fd069e0f1c0b080eb04ca22743bd8747033e02b43d4401b98de0424096806300120314034806505fa34e45cb8c01003634b2096c12d00c6002406280690212019417e800711220f5c3df811726e20b0453c8c01015e18c2096c06300d20424032834f1121042600480c500d2058c0848063025a22a20b1c1090de2018c00480c519b6018c08486f118fe018c0348109034606a4378816301d62df457c83d704d21824628416380c6042437880690352068c96a88a907ae099415a87d70ef61d1c0b183f9179e4c747104163856a1f5c3bd8747118904260348009018a0344084812d869a17541a58fc50ce6126c24c822d043a008c1a28599025a1932084c063001203140d1810908c233ac5c58bf319c2006e131801a82130024062810904663004085c415039a142c001410980c6002406281a3021211846758b8b19be0dfc670410998de300469581a9042e0a3458b40d180c62242056d31d021101a600480c500c602b4034834f18660bf499e87bf05de199c06880c105ae042c37885df1986346c5b28c59022312fc40a410b99ca2cc460c842f0572073496440d180120314034841500c602b4119933d05fa0d3c06886f10622330c68d8b6518b20c5c71c40d18012339460c8d99039a0cd400140698012018c05680c50472030403486f10622346c70581a916ca22ec62c878b1c72122c6f4406980c600246d98c891b1a03440348bae81a30024031823903460302056c5730ae1018e0048063283e1dac0d580ad04720442056c0630012507c3b581ab184a02b437b8de708e64b0a056c0091b6236346cc8c190b6e1cd40d48b3080c7002403180d1023202b4083c2391505034600480c501a2333c37b8cd881a3018c00480c501a2))))) (q (q (q (ReplayFast.packedGroup 6 0x45941c69160872f0e5c1d143d1834e02fa081c3d115d62bec58d8b1d04ca0d54081914c87a3123c6a68c05115631d21d1c3a322b90e1e20b8032817b13bc05e4349881200ca18fc67b09b905ee8f092d28233144c69481191a8e14241e8817b1a8213dc20b85131a521414280888f070e352424d849f04872044359417b87a206c458c84170a2634a40bd8b990a0a29ec18f81191a8e10e469f84cd0a024f446a4417b834e0f4208cc50302f6351412181191a75090e1e8850302f635143ca8c710142300c0d38b9903622c641a48d3c82f7140c1e881b11632069c5cc8515082634f469d83f1048631c4601831502f51456281809907a1140e2898d290a063522289c1bb07a1142e1da82ca8a131bd46a245078cf61022281c5030a0214160db83d08a07140c3778d448a07105c1e8450194f60f4437786eb1a8a351c15684331a7e120c6a044ff86de15e41b644718c4e11c431d86352491009e30a8565004e11341db836e89df0e3c1cd922e89d74c7414944e9a7c205fa239c2bf08e513967a792bb019501ce039931e884310841a1430185ee0c0416440b5816a04b2271c353067e08b40c6825689c3086406d80e10fda05fc12c443f884a1a5c33a88648173237c05c422fa72610fa0e5c7fb0eba0c0436481cb045d137e482939289b718ac8cd44d78afa048c5cd44d5833a1782000c001108e07e442743a589a200ca1ccc4d5073105ae1d291250296452a057c16b015e2c2226ac85500964aa225bccd701fe12da269c4d322ba0e9c8b244d387360e3c8b044c5898a462c0a4908a898b052c0a8904e8983130411c832504551306190831d04290cd6080833486131764184410982120b2215ac2b5067910ce27b843285531b9c6ca427fa31a0524846420d861a09fc33b82a8840310b45a841f3840240cc88481f321f90806100902b03ea40a2100c20d040107960f283af075a0e5485141e583ca0ecc1ce9282885b10b417a833b0ef61df43a3873d1d562f2c65b931d1c390ee67a5849e81130ee40448dbc883f107c11c8323069d0ee604483b9192102ae17380aa897f13e4479869b0a0512f61c193c70b12127a25cc1c3005d12de66b810316b512c634292a8894f00cc06286f5034a058a250cc5b07520e7491544999f5e0e741d99238892f40044064491882e3072246c5231e0507260e48151029e40da0e4d04b029a449a03ad2eb00e90326064848d0b6a0722246c8b71c29122e57785b31695121e4638b730b662f0a242c8cf178111fe57a88c9169111f623e822c82430acc0dd81a51d860b4c1498121016208441e0447d86a602dc12b43c1825e02dc1f34121856606ec14981a5078206bc23e82ff024e031409781e30c3613cc21a81210e7511f61598ec3060a06ec096416182c20b0223ac55b0ac21952239c68310321ac2230c76708c111c631c86270c5a18fc94c44698352059a232c2d11cb9118e1fc86eb043511863f183f888bb06d40b14455820e058a229c4530c060fea223c695088d114e20a80b8888f19dc46f827f0d5e0b3c2a344418a4e02e21edc0a90bae10541ed443d8eb20e0a21cc4ef02461892003c00716b1060e00381828067001c019402f800e00ba210c007084110d6003895a885f001c6e94423800e3afa20fc0070fb9103600387d88817001c6b24407800e2faa200c00717050ffe0038cc487f3001c70743f7800e38ca1f3c00718f10f5e0038d4e87a3001c6a143cf800e2f221e3c00715850efe0038d60877b001c6d24393800e32d21c4c0071c790dfe0038e3e86fb001c6294379800e388a1afc00717a10d760038dac86b3001c5704357800e2efa1a9c007171d0d3e0038bb0869b001c54b434b800e36da1a1c0071b1d0cfe0038cfc867b001c5384335800e343a197c0071a290c5e0038ce68623001c68f430b800e348217fc00715090bee0038a1685f3001c56942ef800e3022176c00716ed0b8e0038c4085ab001c61c42c9800e306a163c00716650a560038b108527001c6ad428f800e366a146c00719490a1e0038cbc84a7001c6574239800e322a11ac007178d08b60038d048457001c6dc421d800e2f6210dc0071c2108560038cc683b7457c8b3839122c5073e10c8f97256907168ca93292331070e267833e835b155c8db41ab9b621b9c6d7419d8d821b0c011419985ee09a415d8f70832f0bd48f58eaa831306240c5418789a2061a0c5c331234d0626384941482ff0b3c89e4171800e35c20b3c00702c234ca0b1c0071a65058600381b7006635bc37a8111836e04440aac0071ad904460db8111025b001c66a4111800e06dc0888b20824f001c5904111800e06dc6b28007034606dc09387dd025a04bc0aa8c25000e356c63c81111a85055600388bb181104ae003812a8283001c79d412f800e2e82096c0071a9e06ac17e80071e762e84095cc791ab617dc6044127836e041c08ec007006635ba083c007020d0446277931d076a0ddc1fa80b725e1042e2e987bf0fd60e4c5fa4109800e3b92083c6eb1ae103ee003812681d70ac448140d18c8620ea062c0071add030e69784811a5102d600380b4818316cc2d88c12816b073460440ad800e38aa044c4c50111029e054822a811332342f88c84804302a410c83070482172c11d866300420cb408786e110ae3cf424c84a5001a0f6406d808880d3) (ReplayFast.packedGroup 6 0x27e02b87b700361a6c3568125283e23cc04f888f0269049600d88f309fa1a6c24d824280870e8408c401ba83e04740bc81250f6e008402b869b07ca0bf400d855504c2010c35682cf05b608bc79985d10c8a3a6c0be4125824a0e04097412587ce0e040bc805709fa1a6c01082610f6e0bf40178293263a1d2439e87fb024a0cfc271818787ea0462092c61b077e049c06580a5024905e602b81e302f2378c0a08187026206442038257039a084c34d802107ca006c11786ad03a23a7a0c8c18702f2378c34d802107ca006c35a86ad045e0744804418783c6058a0bcc05703c60b04010805709fa0f940f485550bfe183c2cd80230856088a02bc1df00ad05a60b1812b825604ba098c26f04d2101a02bc057004104962d7817e80f7060c13f4067a6ce109442e40578d36015c3e688f30afe077ca0f87de80af13f40e1869b03c6507c0ef826105b20b3c16d838111e610ec02b81250d5a1ad4341807b236e4a9414d8067036203340738b34824b15fc2ce868311ed040607386f504e609b45f740e798de099c0b48c12818712740988b7e80af12c413082db059e0b640ef941f11e610ec27e80c3055e0a9c34186ab057e46dc44d92a51d3e039c02b81010c6a038c34e4101805e12b408081b108fd039e8ff924903ea46ea05ec11906d602f42c492f7272601dc06f40c384c20b3c16c81df11e61a6c03d8ee90e721ad203dc2a10d5a15fc987406791e61a6c0ef8191097e039c35686830546098418d941f08760afc15984fd024a0bd403385110206133c08f9357005e4a3c0be807b018610b40cb833b0ef61bd43a38cb9263a387a061c275015635cc080815280cf104c071802f02320dac0618067020247a403b80ab01bd04960c882bf02f2078c0de82bf09fa12e40f184bf0232123c69740e7a83e23cc2bf87de817f123c08c402180420552057c487090901f6163834b06860a3c1ae83bd0d72230c0ed83b080130024071807c815709a413a8cb680fb0c54387807c811b234c12e407d8066002428683a5062a1b441d2803300120c54209807d011a06c435e92cf0b5e17240d381b7005600bc05580a10876045a055c44f0776005c3f440a18326052c0e4407d862a1c3c04681c70066002408c8413036202841d28315036e036c967802f0b92176c0c3843b068a045c35a88530afe16141dc80af024a0974044833900fa40f2046c3a5062a1b4401980090a1a0e940198009062a104c05f86bd0156039c25a92cf0b9202341dd823b001e21ba073c00901c24b8a05fc0090066104c0db802f095e071c08c81b101421e2c21d80e70d5645ac05f8067018611b405780de832707240a281492079060e0a88182819f064c0a2814d20a1007e00f8019019d073e0a29168838f06ec0194193a2560524821417d83f60462004c033087606dc004816b83760b02004c03308761e2c0d881b7022e09ec01783a5062a4b3c21993f31f8a061c05081bb038e064c2c18585034e04640be8f6d001204dc0b580af0406119a0bec17d015e214a0c9c1bb0362064c0e3d28f07aa0dcc74d81a7001e00349fb80e48327064c3d893d903fd064e09f811703260462057c4b704ea02ba0c9c1c711d212dc057840307be0ce41f1418382964142062c0c50c7a136a062d1890c46461a010c11d0dea058c01980c500420892038c489023100861bd8021007306d417f4021804204b2014c3770231008630c81b503c60cb40d786bf094e00cc11386a1086a04dc01c9369261a4f6c0388019001a044c0c183070432008496f885701c200a47b4823d1e7a0cd2014c029050646da0c1d2e7016a44848b780ff04e22baa01cc619036a078c2538227026e10d40d780330072064c0c182ed06b209c407f916f255644920c9c2b9052e064c09340398072008406981ce8327132c30d84050e760b143a38291032614cc05a4227836a078c0d784a7086a0f9c0938293025e13cc1918404844b05c401986e70189073e10c8329060e4b2c0e788250fe502be09f80ae809b013411290c9044e437a112c2250452477a018c1a7094e055401881a5034e0d5622a811c869b004400c8084856b01f408c410b82160ad41a641e583ca046219ac78502310c7e033811885f70d5408c42d7884a474a156c12304450a562e285ff0ca1088e34d881308ed076e1e6873a8247126c4b5410389ee1c5205fc4d10d7a039c0fd80670a1a0e0c297852d017d039e1b590010a0d0256362811d036e0252061c0c307660ea48b040c3a08a0e9c81f40bf870a005c00c8430812b1b1408e843b03760b0420b81b109a210cc0d381370142039c3288653012a088c2d785cd0ba617042cc82ad005e0dac0128117059e0b4c0b587f305364d8405f82bb018634c205fc1db017e048c698810319a5076e8b881ef22f9071e1c681da81cf039c019410b85760ae418b4105800e0bec19e8105078d001e00383350529039e073810b0b9a0e1c2e981b7005e06c4219843b055a4ee41b58117063e0b5c0e3431f89a604620fbc51b26b5042e07383870ca9039e3218409063e1aac26893e90b320e1c156851102164c4438180e708664ee421d80a1254213ec2f681b7022e00bc09b816b03ee0e5c16bc48905ad0e5e14d817d00120e5c09184d71a62301c1728c76872f080c89341f78876045c0e383d1224e07dc891438d872e)) (q (ReplayFast.packedGroup 6 0x9ca034c07d083e001c08e830100360bfc0b1813102190196031830f000e047415e82b3057e006c03e843505fe1ae4170829902ba05dc20f806902560d3c03283bc80c7018c0d48063035e042c03e801b026e10d400382ff05824614088813102ba088415a814701c6412a088c3bd09060d72031c07d00c606f4031801b063602e61df84830815018e00d861902221172003c063000e10bc03e801b023a1ae461280b900c60bfc0038069083e10d408b83bd05ee09a41484117825e019614b81950e8e1dec0cc806480d301a411c406586ba01941a1410d85220cec14184830ef61da40924069850e0e4c200828d0382094a003c06305fe309403e801b026e10d408e832d035e0d8c1408121024e045c00381e9224a054c0fc912280c706a40da801b02ce0afc239806901c2018c46f810c80c70c3416c817f032e0a9c2e2864900c501a614a810f009201a4358423b852a04d625d8820821b1f0c971830d08b604d40868e60832f1f0c18682db02fe08ec2e28649054a13c20b6c0e3063d01f601981a5033e0e04093816d05d60d1c0cb842100f9065e1a381a50062068c0cf812705ea10341df842f0262065a1a3d1af0702046c01682eb068e0f0c07181d1063d0e8e37583f886cf15fc2ce87a3005a0e42195c32b06ce07ec93943a1a4b20464846439fa516078c93f439da462078c91d439b9b3a02dc5d94397a47a078c9194395872a4264101926e872b04640f190a08723127c0c58afe80e7194c0398334871f07dc0219097207e479c0a2904c84030e3c1008d9c871f10b45758ae30bee2c0a1c6c38d03f6077c852438da15e080c9434387a516080c859437786ee427411490ae86ef04640ef927a86e7354471685b718850c6618c90a503c6427218cc119040649ca0bac31902e90d9e195927a86bf14941b383ba86b311fc57585b50915030669b80c1183a16cc0e98d50847b05f49be823c8697061c2854337877a0bec1a14333826208e413182c885bb09a41ff416f80520fb205cc2dd0171016e0b7805a865708a40f1928684cf1324393939104cd0c9627583e6863706ec17f4001800214ec29b416b862a0c6c0b588ee863706ec0aa431595160bd617f802f099e104c9e840b987b620dc22d841501723cf2175c333094e055408d845b082a1102163c263058d09d610181e320f507663778a90839b0b3c9d641c78dde29420b5c033031a05ac0e3802f1ea6063413d81d9012a0bd41758275000628dc0e68a6285d7335c1758a4685eb2a6451c8a6504e20b1a166cacb0e162a52163c1cd00050b160bf92c0855f080c0ef9118855b446c1149112807f4aa488283c8807700ec01f8464842b1bac10a429b85360894021907a853741fc08c922c841b002441241fd83fa41fc101923683fb07dc112907c8007000c8d8820d20ae07f48cf82030535000e106905703be46e435482ad22de47248e0820d20ae077c8dc81192366156c15791b50b060894001839f117e1aac39191bd237646fc21e80950aea16842a586c70cb21b644fc8668855f08341019056855b0ab48dc820d20ae080c8f391b4855b08340ef9056841b0ab48da81f704190ab610681dd07c246e2155c12300b10a6e9b491b4841b038c0014185830a3cc20eac6af07a623920d5c1ab03aa092c123918283ab43ac12490ee835745ec8c4824d21d904060ea81ab0dde04020eace4d0cba36ca02ec475257900de19581bb025e0af403c8363035e06d418382db279600bc01b81bb023a0c6c16c8775065615240b8812709ea075414d805d01f208ec9b191c5086a04f435841d583760c1c1b182db27960f5c03c83e70b8a0af416c81d501c6035c88080490c861514094c1870525012635b86b50092194a02ec12901c2083440f817c806f3a94439817f006e037407087c700860172151c3c105250a8618186c90ffe1c4c28f83be85370aac0508677026e04f4743810c85230ef41e7826b07ed0a0e1bc826b046909fe135840a84e71004135828680cb1074032828e84db0b241a1877f0471099e04b85b7079509860bf92de8093196c024424f808213fa005c4cd0015087e10f81f70099090e16d82cf09d1090691c921503de477211ec69d03ba010c907922f03de475208cc3a9023108be1d5811884530e9c08c422787fa0462112c3af0231088e240811884070e7408c41fb873604620fbc395023107d61c8811883c70e3c08c41df876604620eec3ad023105e6279817882bf057c0fb41db89220b22088c337022101962798064814f029c0ee41d1a33a125a0e4c01b097906b6a09889a8327190c0d641918ab64cd20c6c43b006505e6192824e82bb0cc41664135833a192a092c19f03620d7a080c65d1c9103ce32f8cc081cf156c0dc40c3803203ca05ec34d1e99027e08c84a12622126202bcd670037006c0d8801b09fa0ab40f1801b283e0e0420b805704c20b6c07082cf013e23cc2098aff236e090406183f309fa1a6c05e81011aa2063463d40bd83c6006ca0f8381082e015c13082db01c20b3c04f88f308262bfc8db8241018602f407386f504e6311205ec01b082e357204fc01b04c20b3c47984d101324b3c9f8867b0012104c9c340578036507c47984fd024a144402b864715fe0e7a02bc01b09fa049428887b7283e23cc02b869b0d6a45ac04f815d111e104c57f80bd005d) (q (ReplayFast.packedGroup 6 0x29c0da802f0b5e199c36487ff0e260442053c5ed000e19542cd8599014e02d4183883b05c20b6c2d587c506820d14a2a8022816b4a8403c40a7807200dc05a40918466029c03cc03905de04b416383e6807301e401c8007019602441aa4079800e032c04880fd00f20d5207ec007019602441aa812d0196001c08e81af024e0ad432886550b3603f43008105068a04fc15c80bf1eb60efc08f843f08f2030ca204105827e001c0658091006204741aa843500f206bc096812705720ad47ad40cb800e04341aa81b501960bfc0188137086a04740d7812700f204b415c8f5b00fe0894101919481970474003810d06aa06bc0938079036a16bc09c80cb0d56194c44986050249032e09c8007021a0d5419485af0056032c08284c30ca60b84169859b0b321aa47b184d4820b04e40658007021a0d540d78079036a168c32186ad068a11d422c817d0186471a065c007021a0d5403c81b5035e0414093811d0b5e1d9c3a28801019604b209cc007021a0d540d78127065201e40da811d0b5e4bcc16984c30b46181432186b7024b132c333815b05420f1c272833c8237047426586670d0a0a82088c61b025902d6018812f05de0f9c21b829280fb00c4192812e80630694018835480c7037404d4031823a018c253815500fa067c0938303034a001c01880330d0a0d441e1811b05d611d4217833304da103419d877d0e7a118407c845880c702d40d181a50062129c0aa80070786130417e802f00c6067c0938163006609a4088825680c7068c2538155016a0bf40cf8127000e0474018802f034a0f0c2608063046e058a05ac1a3006206941998141058202d41094121a7be1c6432a41098ca606cc19a40cb81960efa083c1df247102b62fd834b173902966c986ef1c2d0206112804320b607bc8354069844a07dc021909680c34c5c1b7835f08950126449804880b70ed41318178800f105c00381270272041c019841500d20fcc02d84170272058c20a8417000e0294093810700d20f9c1eb840f05dd016e084805b0dd6051a02dc21b04ce0ed40564007882e041c034813906021ae401984150352067c09086eb02a60c740038109043a086c056821704ca17dc2db84c7263a016c15980810e9209e418781ca800f04840a9831d082a06a4017819f020e105c0198069000e006c0a1806102ba059c98e82ed06ae0d4c0928169042e09942db84c700521df47c8818e82cf08d47fc837882bb105c20a80690e961d1c388877b02ce05a40ae82e310f208b20aec3b502b905a6176887906a5059e16a8879067d057605b84f30036105c1f983ed0052102a0a9c415035200bc20b8153014a006c038828682a7041c20b813908a9048620a819f0272041c20b83f3024208e4052845482430a3c1a784f306860ed412280b7263a04843a5801b0e2205bc1ae4147851e04a41a14139882e03fc09c8107082e10541f9829302520f5a09cc41700d20bba094c3b504cd045e3af83d6820f105c08e40ff835e049a052c41701b608441108173000d01a607080db01fe0294034860704c101a607f8068814b105c05280ff0252041c034c87300d1041e01882c3037903fe06d80e1014a01a420b864506aa001c9fd86e3035a395c0f3800d04860d6c25981bc814b00dc0348415082e038406d81a5035e029496586452691029608e81b5005e4fa49b0844501fe04ba034c0e3020e06bc270841707ce041c0528415027200bc15a8417028e01a48338269062e13640e8833720d501a60a38107033e029420a8139005e0ad4270841707e6054c034847d09b2001c0e88121022e41ea034c417082a04e40178107028e029415a815d09b2001c0e880db00d1054e134828f02a60d3a034c069205d05760cf8415005e0ad420b83f3045a036c1a981532059051e20a8139005e0ad420b814682a709a41a183b504920b2a0a3c2b9050a0572083c415027200bc15a8417028e041c14282b902a60576160907904d2058a0a9c41509c204e40a3802f02ba105409c802f082e138415a81a501b60a8c8154107820e00dc0a9415d856a105420b83f307ae0a4c1da80db034a04bc1e082cb049240b20a9c4170259041e20b812d082e04e40de811d01c21f0c0b1811b020d051e20b84e107cd04e620b81a9036a04a4098801b02cd04c61a88006825708643dd82588253105c0da835481ff049c07f87670e761d1c1498171078209da07fc12701fe04b2090c23904560a3c1a18139069d045e20b8415000e045c019812105f61bac1c44121800e045c01983a2822f0dfc17d821a80d300cc0d7833700d20bec231406980d20e22040c0810dd60c4415b82f8822303fc230873d0efa227416e82690429020654582b7061501a6375837e80c70c2c3758316800f0474362801b000e018c032841500d24e6c030881d02c60204098815d0c0e088439b406187064ee499480608103038c04f406980ca1054031801b057e02e4017406580c6001c0328069088e194432a8603010101a603182bd000e0acc03e8169012201960328063000e01a40da8447021a114c800800702c604c41eb83bf05f604a4916406980c60dec03e842f037a0434034406580c601f415f82bd00ca06f2086c15d0b4e051a032c063057a0afc15985af00560c3c032806906623c240a34069800e047418082ff003601f403482390262) (ReplayFast.packedGroup 6 0x15c03380fb00e60344027852d0a4601f407080a700ca00ec06d80b9017e01c4044831f00ea1634a28811b012e02ac0568289020102b60b3936701da1f3408940ab863e003c00683bb070a109400084b4812f03440038d51015a3872044c36b03720dbc87d800f001a08fc1dd80550112049c000844c8113146c62a8daf04ca037a033c0fb01b6001c039805704ba01c465f859304ba001c0398071197e01f4646858d017e32dc08d812119961bac664405780fa001c02b85830b02161405380e301f6019401d80db023601cc12e805b00e2097415a8067206a139c8424067811214c445e82690576019c216405b817e01c465b810f197d015e02d800701f601cc038805680b7001c03e80e101a2025c03c859d0ab621a401685590692016c05380e301f6019401d814700e60acc05a932900ce080405f80aa816b354405a817b0631016e03e80d1000e35441f98065176636746de8c8d00b6076a05ac8bd019a0e5a056c0ad1c85025e04b80b5000e03446a880e100f216742ad88690ab20d24071803b00620c6419c835902f7032419086eb20be318204bc0db000e01f401d8b35016a09749d7800700fa36740688d5101c201e42ce823f0ab2076c1a48097009a074c87183e9217505e607e817b1f3a3e6c840820302f248e20bdc0fd03be39d473981fb20fa05e697b836100ee03fc237936682ef05dc37a86ef1c6105de69b86e71b4105ce8f4865280eb01d49178119210105c6017819b019d05be074808b06c103a6988836b0aa20db429180e903c905ae05183d9094a032a034c069072905a60b581dd02d105ae0b581f7008649c20b5c16b24ed029605286f5055105ae0f1928282d307ec114926e81030a6c040841882bb03fc0ae416181fe05820b3c4250175058e1d08043044a42220b0c0a30195057607e82d682b70e34319862102af4a2410190b08123055c0fb809082af49640f1925e82ab05540fb80432455055691b81e32459054e0a981dd03f64a120a9d28903ee4a4a0a3c559005a1ac20a1c3970c3a0e720a0c637065504f68878229221500861b380208277070c01041398722008209ac24f004104c67378020825f0aac010405980b20082005c00b004102ee05d8020807f00fc010412382460082096c4ff0041049e1cc80208207040c010412583920082090c7810041047e0c48020823b062c010411b893e008208bd3d1004104463ca8020821f19c4010410d88220082085c8550041026604c80208213383401041058a3a008207fc4f7004103f6266802081f706dc01040eb89f20082068c4130041032e28880208173143c01040a78a1a0082051c4cf00410246021925680f3013c458407380e605aa03ac1df045241ea027c20d009d01ce17a802103760084017841300ea2a2c03980210c3223e43778433152201fc54a822700524a0c31e923680eb008430c80790afe06ec18a86d7005e104c26780750c1a4bac2d483dd01464ddc14488ee811721640104079804201e401784130c3202d40458091014e07dc91e408b804206ec0458314812300840dd8090814f029c94240b58b0603aa053c20303c642b493c80d70ab6153c12e4091804201e401784130c32070ca0a84f715164ca432086ef059a4a140148a90811717c40ec407d8376008203cc2f500e501d601084cf0afe01d2039c021151606ec0d3807303b200bc30c86ef144e11ac477827b147101ce01081bb038d01960d3802080a3096412f92bd0ad900ee0d88020807345840a29192806f20146554031806e09d4915402180620082019c039000600cc3e84039840a083c028403784ea046483e403383e2082483340318076034c01b8031011606f40198039000e011403e806500f21a541ad867500e64d1201dc08b007600cc01b8007006220a2045c03706aa022c0988090811700dc00d835480e70484232403b80e600cc01b800706aa019400d829505e2043c03c86751ec60b4416c82e100761b7c09080d108f61abc0b0816280f30bc411d4073806600dc003835500ca0a54178810f1d1e04d2019c03706aa00cc01b80390666001c01886d700ca006c1a8811d085e0c54180816304fe04ba019c03700720ccc0038031006601f436b801b014e042c18a8079027609cc045859f03ae440c25492a100e5022e019813b0062000c07d826b0115029e03e801b012300dc234407d806e0d5203cc0370072001c11c82c9062e195c1634037806e04740d78127065a0d8c0188039036a006c21a86d7062a04bc14b812d080a0c8c1f34037836a0bfc048811d000e01e432985990ca200e41f3807d1d0606bc01b809d024e045c177407d825a03fc08e80390c361cec3a3807c812306d417f80710815022e1be82c7065d01e60da8039006201e417f811d086a022c15e81af024e0f9c2118091081600c4276812f080a04b2048c031043a0c2c14f8404811706d403c82ff035e049c0458037060a0d8c16c80910a8e1a1405c4091800e19540ea85af0235022e01c93e9000e022c183834105b6034407e8654811700e49f480b50c1d01e601c800727d2029c32180790b9e175c0ab80911d060af41828363260e0b640bd81092036022a03cc0a70b4600cc03c8037057a0d8c2f487530ac621da03cc0a70196502c03c40fd81163db40ff40cb814e04f432186ad023a06bc09383031186)))) (q (q (ReplayFast.packedGroup 6 0xc002930524aa3cc4067400b8002001c0b5800b01ca03ec017800527ad002e07d802f000e000406b8069000a0a72003c00102d205f40368172800b001c0008003001600343548004801b0004006400b8b060acc358838b07c200ec159813f00160282006c3e102c5002e79892f6800f00043528005a3ce040a001c00101164ca2000c0d10006029c00280010ad64bf4994810b0d4a205a000c005000e03ec039806501c60344000803101ce37149ab80de80030014003802101c6000400586370c560e1a005c00501a2001c03c400581c60004002816d011218dc31e862b071a055c2b08024800b00ec07d80e3014e000c07e80d126d200149dc808323d2109400b800d00164c5406184b5202e110a002c0a7000603f400080d1000e0074002802b009e4bdc1c1801702ba1094a1186bd0969001600d801d0009000e00780070042003c068800700f20344001836b000200b40a186370c560e7a016c00f0006001c8f1401b80a20074924400f80364da4016800f01a2000c1b580e1000e014c92490d7245e013403a91fd078a162406c80fb027a492c26f8073049a02fc6514053803600b400780d100060dac0008051000247b431b837680a300743159298805b0344001836b000e013c016816d009b4e4c03a402d8006009400380d1009e003c1b5800100364e4c31590b1023249f200dc00301a20dac0b6400f81a2000c1b58001000e006c2d7804f001e00960688007236e00249c3401b8036038c1bb401b8c5e0002002c63d0c464942001c001000e001495e801b003a148c001800f8c7a188c928827d246608bc0fa9085272648f2001c001000e001495e801b003a003c06880032532157c35640038a461504315924f249215d436c827d0ac6157c9178003249a06fc32c80250bde19a422f8029070648e2012cdfb05f6388200ec61d0c6e18bc925401b800a000407080d1000e155c2ac88690692006c064807d0dde030200dc07d0aae003c02985590692001c07088690aba156c00292bd0a8200040688177014a006c17d927f0c5648c200dc01b04e20c9c001925124a606fc2ba85ef0cd9006e60b86ef18a1003e0038005257a0004068801d001e09f400d400f801e0076003802d000a4af4291800127264bdc1c5803b0032003407d811500e6037c315863d039e0312002c5250a46001c075800502724bb4167801d074a009200ec007000a04e407080eb25da0b6c1678663024a00b400080d10bce006c0a0814280374c442a8815b013d001605c800715fe006c06380d1002e4c5409c83310d7e00149b493b904b20b9c237401ba3d20016002800715fe0474007c02d02d90016068836d001a47a40688551262209f4000809f0c6e0e32000c0e101a2001c026800521f608fc07180fb017201cc000931106d60db429c8523001a4bdc1c680bf0959000605c80db014e001400080e101a2001c00d856508920dbc007800d262a0154226943526461afc16f82e900a2184a00dc00701f601cc01d80d1000a43ec02680011aa203841f98349003a006c95e8126803b08fc60580711c4a2d840948e48800b00040038005004205b2002c001000e00140928612800b001c00080fb00e6034401d8065277247b49b490b706ea013400e85ed00fa03841f981cd000a4ad402b802106ed015e6a8835906e602bc1da84f307d61e7c39e8eab0fc612b407c8166809b00040688007009e4e0c9758331023a013439985e70dfa0e940d082d302da42dc1b2404d81a2001c000804f27064bac1988009032646dc2b0816d26d204aa00ec05700fa001c6ce80d11aa20ed400085ed07e601945d982cb191a0134030811f0ac2156c2b2805f06920072030c0570002034400392bd06d6017c02792ea80bf034402b90fb000e01f401d8b351aa236741da80e107e608fc14481db04ce34da02bc0070002038c0268021063d013603e80071b3a03446a883b5000217b41f9806517660b2c646803b166a036c27980e106ea4da42c4812507d60734975879f256a1cf439381da803b034400381d10aa209f4060838c8003001c07d8073017e03ec01d800101a243ec026805701c60c7c1c192f7003a036c9b4825d000e019465b8125012d00760b3810b054a030a000c00701f601cc06d806501c6013402b807d01a20384000831f00ea4da41c1825d00c2019c2218009047e02fc0ae8cb68003036c00e825d048a001c06880e100fa015c02680a701c6000407d807300ca01c404480ab00be07ec103905c80bf055c85190272066017c2bb83e9010d02ae0a88203029a05240ef926122ca05648cb40898112080c0834089a0fa07ec840401d800e0344070807d00ae013405380e301b6000407d807300ca00740448071015a027c0bc84ab03da02ac157902c815b02b40ef81fb214e092c81840ad82ae092c15790328157389405b8bd28113001c068807d00ae038c06d80fb00e6038402680a70002007405f87a1196e4f740388cbe803b0ad474f801d20ba07ec8304061a0120e6c0f94001a6d20e0c97b825d002e00341b7836d0ff204b41af8179047e019ca28800100c1019e646826f17d9013600380d1009e14b4291805700fa038403393690b1e029c07180b902360c7c1c6836b06de43ec087800f001a08fc1dd8055011204041b98029009a302a044c6bd089a1b32033c0e3000e) (ReplayFast.packedGroup 6 0x1e09d8134800b000c000800701ca011c006800506e24ddc29181e5070603fc09d40058012002c0008003000e03943f88289000a045c07d807108362a2a006c16f1b8a0792005c0030002001c07287f1051201f469b8009000a045c049803b01f600341d8873b001601c4545400d80e2282a005c07d01f61d1c005820b14f1002e032807d172d0026006807d1a6200340049329001e000400380e50006011c6e280a90fe20a24002811704de002a009c0f31911004680682650015003e00081fc80171a3c62b40098002000c00380e5000a045c00687f100ca01f40f2816f277201fc05484710c9e14c46058cbf1c4a2f4c1728dae800f000c000800702de05843804007800600040f2855b01a6019403e80fb001e004400383710096146c0228009021a04440058a8b0026088c56386eb1525004e54a86eb1599002e05f80711b4638e43758e36801303ec0008073017e01c40678e19044e38d2003c001000603ec032800f002201f407e8007001600242eb801680170194005801f01f600ec000800f00060044009836901fa00542138e8f022619d422b40158002000c07d8065001e004403e81e5000e005400c855b0046161401980030ab606042f1818d0581006600380fb00fa0194000800f0006004407e85c30b8e005e0398071022e040200ac00306d20fba003c0650002000c07d800f0022034c07e8006801703ec03e80650076034c00081e5001e000c008800b002604dc1b4855b018e234c0f5801508a203bc9a28019002e0074162859e803b0b040194017802603ec03e806501a600040f2800f00060044005813706d2234c063801501de00740f58451268a009c012810d00e60b0400b4027800201f401d80d303ca000c2ad80fb00ca003c008836911a6002c009813703d6031c00a80ef08a24d1400c824325810096000800301f6019400881e50302123200ec00100fa034c0f2800301f60194007801106d2234c0058013026e031c00a80ef08a24d14998809b06120274039801b80e2040200cc58504a209540ce809b0bba0c240ba4015885200040f280f705b20b849bc825a802703ec032800f026e00040f28581000603ec032800f00220da4069800b002a114400980f50032006c03986a90ca2124c7ec930d0065006e000801b03c9004e00081e50026006e354801780f607dc262401381f6000c0008065001e00441b488d303ca034c00581fd00fa01cc32885d700250056000800301f60194007801103ca1a940919176802307942ad802f06de039c008851b02e208940fb9041028a413a007c003000207942ad80d300ca03ec007810f02621604037819d00aa4d5c07f80fd084a12d4047806f004e005401f400f8002079407f800302764c42006c0010115002e000800b0c862fd4082400b8afe028c001855b0002002c08b83dd076e1832005c0010afe168c3f7802301d6026409d933a800f2fd4065400581fa028c8ce4003800a001c0018583001a0ac4005400d800a0f84001c0070006000403480d7222e078c8894007800a000c0008043044a001c03491ab205d001e0fb8043000a000c06b83e122210016001800102fa001402181dd01ae4452002c00102fa000c06b82ac8007001405880030002001c0be80e501f601cc0058043044a0e3c00180fb00e600040be806903c20034826814b02c64a5c040400b8006000407d807302fa01a42c1803b01ca002c006807b0d521aac08192d902123cc2006c58324aa022c9ba400b8006000407d807302fa01a48f380ce800f001c005800f002e000c07d80730002457c0a7814524b24644032800c801f0f84007401783c6000c07d8073000e002c0078017029e01940a2800107c202448ca800d801a057a00bc00107c2458a007c00101f605a4036800503c208f2005c00701f6000401e800b00020f8400782312322078c8ca400f800603ec03980010296024401d86ab069a005a005d0e702d1001e07d800503c20004003816900da08f2003c1f70086000c07d8073000a07840588001000e160c2bf858102aa097493a82470c5a016a003c003261e07dc021800500020f840aa81ef23a1001605880030002001400380fb00e6003c02181dd03ee483c905806d27ae022c01d801b228e0514005917e803700f414593212406052c8bf400f8006000400380fb00e6483411481e3242e484c03693d7011600ec0079149007a0a2c990920502964602007c00100e605148c0800b80ca0d340994007800e483408c906e800f010c112906a800b0004002936900d1001600281dd0086000c00080fb00e633448d48169007216449364005800200148d4936902d10016001800102fa01a407287b101f60014045807302c6060c0a7815126ea410a002d3010d52040a001c0070002003c00580dd00060f6c3ed93690101000e007800b01ba03ec01780030009003e00385950076019407d800100d203741a6816b005e003c02181e3001a1ff40e2814b028a02448b186ab002f042476d400f81f6000403480dd02d600ec032800d00d20d343fe8123001e03f430881090d0a02ec0618084801f00bc03880bf1bfa386476d818722be05148c8400d80d204bc1a68e648007089402180dd000201a4006807700060c4c826400da5fa001a001c0070002037403480fb00060612002c007000201a42c1803b01f6)) (q (ReplayFast.packedGroup 4 0x14c2006c0030002001406e813b17ea158407d800900e60124000813b000a03ec03980dd17ea0434001804101d62a2c9fa8561094601f401a938d0012000400280fb000e4f6400786eb152a0034548400f800a001c9ec800901f600045668abd001b00a434e81dd0481002e002800727b200240008471047e087c6054009800a00242bf80032262002c00080a3022e4bac0c892bf00c5002e05180010c86032c06e8bf48013001407d800b00e6000400191310146045c0038009032201c41a6807d007604043448f4c8017000400180052262028c08b8065000e002439093d701f601049c6819100fa035c04a803b09260fec05e8e8f0d1a1aa40058545035607dc006807102960044910400d951600343758a91092a289a006ca2f092a2af2005c003000a000489880fb00824e3406b825d012a01f4051811700162a2c1798a508017000c00280012262035c04a807d0146045c00280fb000601049c6825d000e01c40094009800600140c891310002002425191770016003433a81810ca100360028003032244c400484a322ee03ec03980eb000e01f433e801a8017002400180052262008432180dd02c900260018005027644c2003c00501fe000c00380010116001407d8003008200ec005837101aa148c004400b884a03c2004d39300b1) (q (ReplayFast.packedGroup 2 0x1e00280010006010407d80d7000e037409d8bf527ea1584251800d006a02cc9c693d9001e0024002800727b200440fb82408023000434e400f800207ec0ee8207246d003609d80eb001a000c0028041000e002407d834d010a01ac00780370d69003e002800727b2002400180410002054c329808d00e2) (ReplayFast.packedGroup 1 0x2000c00280410012001c87d80e906de201c07e80dd0caa032c075805d0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32692 : (runProg 6 (evenMask 217) (s32692,get4 s32692 0) p32692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h27 h44 h64 h72 h80 h88 h91 h100 h103 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,Z6614,(R u1 Z3 1)⟩,⟨(R u20 Z999 20),Z4904,(R Z7575 u88 88),(R u20 Z999 20)⟩,⟨Z2041,(R (R Z5443 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2817,Z5798,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z172 72),Z4194,(R Z6823 u88 88),(R u72 Z172 72)⟩,⟨(R u93 Z1299 93),(R (R Z4995 u27 27) u91 91),Z7761,(R u93 Z1299 93)⟩,⟨(R u44 Z2244 44),(R Z5532 u100 100),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z2986 124),Z5996,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z472,Z4446,Z7092,Z472⟩,⟨(R u29 Z1509 29),Z5110,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z5623,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,Z6178,Z3319,Z3319⟩⟩,⟨⟨(R Z695 u16 16),(R Z4582 u100 100),Z7324,(R Z695 u16 16)⟩,⟨Z1791,(R Z5227 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2603 113),(R Z5712 u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z6438,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4078,Z6690,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z4923,(R Z7634 u88 88),(R u93 Z1083 93)⟩,⟨(R u45 Z2090 45),Z5463,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2844,(R Z5822 u103 103),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z285 72),Z4234,Z6848,(R u72 Z285 72)⟩,⟨Z1348,(R Z5014 u100 100),Z1348,Z1348⟩,⟨(R u109 Z2317 109),(R Z5551 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,Z6035,Z3042,Z3042⟩⟩,⟨⟨Z513,(R (R Z4494 u27 27) u91 91),Z7174,Z513⟩,⟨(R u29 Z1557 29),(R (R Z5133 u27 27) u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z5646,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,Z6238,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z807 80),(R Z4630 u103 103),Z7490,(R u80 Z807 80)⟩,⟨(R u44 Z1829 44),(R (R Z5253 u27 27) u91 91),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2682 49),(R Z5731 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3684,(R Z6476 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,Z6755,(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z4959,(R Z7661 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2152 44),(R Z5483 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u64 Z2860 64),Z5848,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4338 u103 103),Z6918,(R u72 Z328 72)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5036,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2334 45),Z5575,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6072,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,Z4527,Z7212,Z567⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5153 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2522,(R (R (R Z5666 u27 27) u91 91) u100 100),Z2522,Z2522⟩,⟨Z3455,Z6282,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4666,(R Z7510 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1937,Z5281,Z1937,Z1937⟩,⟨Z2762,(R (R Z5753 u100 100) u103 103),Z2762,Z2762⟩,⟨Z3756,Z6518,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4147,Z6800,(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z4978,Z7699,(R Z1199 u88 88)⟩,⟨(R u44 Z2193 44),Z5504,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2934 113),Z5958,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4392 u103 103),Z7011,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1493 93),Z5068,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z5600 u103 103),Z2382,Z2382⟩,⟨(R Z3260 u128 128),(R Z6124 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4556 u100 100),Z7251,(R u80 Z602 80)⟩,⟨Z1735,Z5179,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R Z5688 u27 27) u91 91),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3533,Z6396,Z3533,Z3533⟩⟩,⟨⟨Z936,Z4694,Z7535,Z936⟩,⟨Z1976,Z5420,Z1976,Z1976⟩,⟨Z2781,(R Z5773 u100 100),Z2781,Z2781⟩,⟨Z3823,Z6564,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3888,Z6622,(R u1 Z10 1)⟩,⟨(R u20 Z1003 20),(R (R Z4909 u27 27) u91 91),Z7583,(R u20 Z1003 20)⟩,⟨(R Z2052 u8 8),(R (R Z5449 u27 27) u91 91),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2828,Z5805,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4206 u27 27) u91 91),Z6829,(R u1 Z200 1)⟩,⟨Z1310,(R (R Z5000 u27 27) u91 91),Z7783,Z1310⟩,⟨(R u44 Z2251 44),Z5536,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2991,Z6008,Z2991,Z2991⟩⟩,⟨⟨Z488,Z4462,Z7101,Z488⟩,⟨(R u93 Z1529 93),Z5116,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z5630 u103 103),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3325,Z6190,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z711 80),(R Z4588 u100 100),(R Z7339 u88 88),(R u80 Z711 80)⟩,⟨(R Z1815 u100 100),Z5234,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2613 113),(R Z5717 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3639,(R Z6450 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4083 u100 100),Z6734,(R u1 Z36 1)⟩,⟨Z1111,Z4928,(R Z7640 u88 88),Z1111⟩,⟨(R u109 Z2116 109),(R Z5467 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2848 64),(R Z5827 u103 103),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4247,Z6853,(R u72 Z289 72)⟩,⟨Z1355,(R Z5020 u100 100),Z1355,Z1355⟩,⟨(R u109 Z2321 109),Z5557,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3087 124),Z6048,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4499 u27 27) u91 91),Z7178,(R Z536 u27 27)⟩,⟨(R u93 Z1581 93),(R Z5138 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z5653 u27 27) u91 91) u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R Z6248 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4643 u103 103),Z7495,(R u80 (R u72 Z814 72) 80)⟩,⟨(R u44 Z1833 44),Z5259,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2719 113),Z5736,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3691,(R Z6484 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4113,(R Z6767 u88 88),(R u65 Z69 65)⟩,⟨Z1155,Z4964,(R Z7673 u88 88),Z1155⟩,⟨Z2170,Z5488,Z2170,Z2170⟩,⟨Z2878,Z5858,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z334 72),Z4350,Z6950,(R u72 Z334 72)⟩,⟨(R u29 Z1476 29),Z5041,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z5582,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3183,Z6084,Z3183,Z3183⟩⟩,⟨⟨(R u44 Z574 44),Z4532,Z7219,(R u44 Z574 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5161,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z5671 u27 27) u91 91) u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R Z6356 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4671,Z7516,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1946,Z5293,Z1946,Z1946⟩,⟨Z2769,(R Z5757 u100 100),Z2769,Z2769⟩,⟨Z3771,Z6535,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4159 u103 103),Z6807,(R u65 Z116 65)⟩,⟨(R u20 Z1206 20),Z4982,Z7707,(R u20 Z1206 20)⟩,⟨Z2209,Z5516,Z2209,Z2209⟩,⟨Z2965,Z5966,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z4407,Z7054,(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5088,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z5606,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),Z6134,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4560 u100 100) u103 103),Z7279,(R Z615 u108 108)⟩,⟨Z1756,Z5188,Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R Z5696 u27 27) u91 91),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3547,Z6410,Z3547,Z3547⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4704,Z7542,(R (R Z984 u84 84) u91 91)⟩,⟨Z1996,Z5425,Z1996,Z1996⟩,⟨Z2785,(R Z5778 u100 100),Z2785,Z2785⟩,⟨Z3848,Z6580,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,Z6658,(R u65 Z21 65)⟩,⟨(R u20 Z1007 20),(R Z4913 u103 103),Z7592,(R u20 Z1007 20)⟩,⟨Z2070,(R Z5454 u100 100),Z2070,Z2070⟩,⟨(R Z2836 u103 103),Z5810,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z244,(R Z4215 u100 100),Z6834,Z244⟩,⟨Z1328,(R Z5004 u103 103),Z7803,Z1328⟩,⟨(R u44 Z2260 44),Z5541,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3023 u27 27) u60 60),Z6016,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z505,(R (R Z4470 u27 27) u91 91),Z7128,Z505⟩,⟨(R u93 Z1533 93),Z5122,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5634,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3335,Z6202,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4600,Z7354,Z724⟩,⟨Z1821,Z5243,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z5721,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,(R Z6457 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4090 u103 103),Z6739,(R u1 Z40 1)⟩,⟨Z1118,Z4936,(R Z7647 u88 88),Z1118⟩,⟨Z2133,(R Z5472 u100 100),Z2133,Z2133⟩,⟨Z2852,(R Z5837 u103 103),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4316,Z6870,Z300⟩,⟨Z1359,Z5025,Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R Z5562 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6056 u88 88),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z556,(R (R Z4510 u27 27) u91 91),Z7202,Z556⟩,⟨(R u93 Z1594 93),Z5142,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),(R (R Z5657 u27 27) u91 91),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,Z6258,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4650,(R Z7501 u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1837,Z5263,Z1837,Z1837⟩,⟨Z2748,Z5741,Z2748,Z2748⟩,⟨Z3725,Z6496,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z88,Z4119,Z6771,Z88⟩,⟨Z1186,Z4968,(R Z7678 u88 88),Z1186⟩,⟨Z2182,Z5493,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u128 128),Z5865,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4363,(R Z6972 u88 88),(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),Z5047,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5588 u27 27) u91 91) u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),Z6096,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u44 Z585 44),Z4540,(R Z7232 u88 88),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5168 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z5676 u27 27) u91 91),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,Z6368,Z3491,Z3491⟩⟩,⟨⟨Z908,Z4679,Z7522,Z908⟩,⟨Z1962,Z5298,Z1962,Z1962⟩,⟨Z2773,(R (R Z5762 u100 100) u103 103),Z2773,Z2773⟩,⟨Z3799,Z6546,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,Z6812,(R u65 Z126 65)⟩,⟨(R u20 Z1214 20),Z4986,Z7735,(R u20 Z1214 20)⟩,⟨Z2235,(R (R (R Z5522 u27 27) u91 91) u100 100),Z2235,Z2235⟩,⟨(R Z2972 u60 60),Z5980,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4419,Z7082,(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),Z5096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2396 45),(R Z5612 u100 100),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3274 64),Z6146,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4564 u100 100),Z7309,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1762 u100 100),Z5211,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2578 49),(R (R Z5701 u27 27) u91 91),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z6418,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z991 20),Z4715,Z7558,(R u20 Z991 20)⟩,⟨Z2003,Z5430,Z2003,Z2003⟩,⟨Z2795,(R Z5784 u100 100),Z2795,Z2795⟩,⟨Z3856,Z6588,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,Z6668,(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z4917,Z7608,(R u93 Z1070 93)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5458,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2840,(R Z5817 u103 103),Z2840,Z2840⟩⟩,⟨⟨(R Z270 u8 8),(R Z4223 u103 103),Z6840,(R Z270 u8 8)⟩,⟨Z1336,Z5008,Z7833,Z1336⟩,⟨(R u109 Z2313 109),(R Z5545 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3030 124),Z6024,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z509,(R (R (R Z4482 u27 27) u91 91) u103 103),Z7139,Z509⟩,⟨Z1552,(R (R (R Z5128 u27 27) u91 91) u100 100),Z1552,Z1552⟩,⟨(R u49 Z2494 49),Z5641,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3352,Z6214,Z3352,Z3352⟩⟩,⟨⟨Z750,Z4608,Z7371,Z750⟩,⟨Z1825,(R (R (R Z5248 u27 27) u91 91) u100 100),Z1825,Z1825⟩,⟨(R u124 Z2659 124),(R Z5726 u103 103),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3671,(R Z6464 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,Z6751,(R u1 Z45 1)⟩,⟨Z1140,Z4955,(R Z7654 u88 88),Z1140⟩,⟨Z2144,Z5476,Z2144,Z2144⟩,⟨Z2856,Z5842,Z2856,Z2856⟩⟩,⟨⟨(R Z321 u8 8),(R Z4332 u100 100),Z6887,(R Z321 u8 8)⟩,⟨(R u20 Z1427 20),(R Z5030 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2330 45),Z5570,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6064,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4516 u100 100),Z7206,(R Z562 u91 91)⟩,⟨(R u64 Z1624 64),Z5147,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),(R (R Z5662 u27 27) u91 91),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,Z6272,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z822 80),Z4656,(R Z7506 u88 88),(R u80 Z822 80)⟩,⟨(R u109 Z1906 109),(R Z5270 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z5746,Z2756,Z2756⟩,⟨Z3735,Z6504,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,Z6795,(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),Z4972,Z7689,(R Z1195 u88 88)⟩,⟨(R Z2186 u108 108),Z5498,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2895 49),Z5919,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4375 u27 27) u91 91),(R Z6977 u88 88),(R u72 Z386 72)⟩,⟨(R u93 Z1489 93),Z5053,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),(R (R Z5596 u27 27) u91 91),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3216 64),Z6114,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z594,Z4552,Z7244,Z594⟩,⟨Z1729,Z5173,Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R (R (R Z5681 u27 27) u91 91) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z6384,Z3506,Z3506⟩⟩,⟨⟨(R Z931 u84 84),Z4688,Z7528,(R Z931 u84 84)⟩,⟨Z1972,Z5306,Z1972,Z1972⟩,⟨Z2777,(R Z5768 u100 100),Z2777,Z2777⟩,⟨Z3816,Z6554,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4182,(R Z6818 u88 88),(R u65 Z130 65)⟩,⟨Z1254,(R (R Z4991 u27 27) u91 91),Z7744,Z1254⟩,⟨(R Z2239 u108 108),(R (R Z5527 u27 27) u91 91),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2979,Z5988,Z2979,Z2979⟩⟩,⟨⟨Z459,(R Z4432 u100 100),Z7086,Z459⟩,⟨(R u29 Z1505 29),Z5101,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5618,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3284 64),Z6154,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z671,(R Z4568 u100 100),Z7314,Z671⟩,⟨Z1786,Z5218,Z1786,Z1786⟩,⟨(R u49 Z2589 49),(R Z5708 u100 100),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,Z6430,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z995 20),Z4729,(R Z7569 u88 88),(R u20 Z995 20)⟩,⟨Z2033,Z5438,Z2033,Z2033⟩,⟨Z2804,(R Z5792 u103 103),Z2804,Z2804⟩,⟨Z3868,Z6606,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z6616,(R u1 Z5 1)⟩,⟨(R u20 Z1000 20),Z4906,Z7578,(R u20 Z1000 20)⟩,⟨Z2042,(R (R (R Z5444 u27 27) u91 91) u100 100),Z2042,Z2042⟩,⟨Z2818,Z5800,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z178 72),Z4196,(R Z6824 u88 88),(R u72 Z178 72)⟩,⟨(R Z1304 u91 91),(R (R Z4996 u27 27) u91 91),Z7770,(R Z1304 u91 91)⟩,⟨(R u44 Z2246 44),Z5533,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z2987 124),Z5998,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z475,Z4450,Z7093,Z475⟩,⟨(R u29 Z1510 29),Z5111,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2433 u103 103),(R Z5626 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3320,Z6182,Z3320,Z3320⟩⟩,⟨⟨Z696,(R Z4583 u100 100),Z7328,Z696⟩,⟨(R (R Z1812 u100 100) u103 103),Z5230,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),(R Z5713 u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z6440,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4079,Z6717,(R u65 Z31 65)⟩,⟨Z1095,Z4924,(R Z7635 u88 88),Z1095⟩,⟨Z2107,(R Z5464 u100 100),Z2107,Z2107⟩,⟨(R u64 Z2845 64),(R Z5823 u103 103),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4238,Z6850,(R u72 Z286 72)⟩,⟨Z1349,(R Z5015 u100 100),Z1349,Z1349⟩,⟨(R u109 Z2318 109),Z5552,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u91 91),Z6036,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z519,(R (R Z4495 u27 27) u91 91),Z7175,Z519⟩,⟨(R u29 Z1567 29),(R (R Z5134 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5648,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z6242,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4632 u103 103),Z7491,(R u80 (R u72 Z808 72) 80)⟩,⟨Z1830,(R (R Z5254 u27 27) u91 91),Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z5732,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3688,(R Z6478 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4106,Z6756,(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z4960,(R Z7662 u88 88),(R Z1147 u88 88)⟩,⟨Z2154,(R Z5484 u103 103),Z2154,Z2154⟩,⟨Z2867,Z5849,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z329 72),(R Z4340 u103 103),Z6946,(R u72 Z329 72)⟩,⟨(R u29 Z1470 29),Z5037,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z5576,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6078,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,Z4528,(R Z7215 u88 88),Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5156 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z5667 u27 27) u91 91) u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z6350,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4667,Z7512,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1940,Z5283,Z1940,Z1940⟩,⟨Z2763,(R Z5754 u100 100),Z2763,Z2763⟩,⟨Z3763,Z6520,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4150 u100 100),Z6801,(R u1 Z103 1)⟩,⟨(R u20 Z1202 20),(R (R Z4979 u27 27) u91 91),Z7700,(R u20 Z1202 20)⟩,⟨(R u44 Z2197 44),Z5505,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2939 113),Z5960,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4395,Z7027,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1494 93),Z5069,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z5601,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u128 128),Z6126,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4557 u100 100) u103 103),Z7257,(R u80 Z603 80)⟩,⟨Z1736,Z5181,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R Z5689 u27 27) u91 91),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z6402 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z962 u27 27),Z4696,Z7536,(R Z962 u27 27)⟩,⟨Z1983,Z5422,Z1983,Z1983⟩,⟨Z2782,(R Z5774 u100 100),Z2782,Z2782⟩,⟨Z3824,Z6570,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3958,Z6624,(R u1 Z18 1)⟩,⟨(R u20 Z1004 20),Z4910,Z7588,(R u20 Z1004 20)⟩,⟨(R Z2053 u8 8),(R (R Z5450 u27 27) u91 91),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2831,Z5806,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4207 u27 27) u91 91),Z6830,(R u1 Z201 1)⟩,⟨Z1316,(R (R Z5001 u27 27) u91 91),Z7787,Z1316⟩,⟨(R u44 Z2253 44),Z5537,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2997,Z6010,Z2997,Z2997⟩⟩,⟨⟨Z495,Z4463,(R Z7108 u88 88),Z495⟩,⟨(R u93 Z1530 93),(R Z5117 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5631 u103 103),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3326,Z6194,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z712 80),Z4594,Z7344,(R u80 Z712 80)⟩,⟨(R Z1817 u103 103),Z5236,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z5718,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z6452 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4084 u100 100),Z6735,(R u1 Z37 1)⟩,⟨Z1114,Z4931,(R Z7643 u88 88),Z1114⟩,⟨(R u109 Z2121 109),(R Z5468 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2849 64),(R Z5831 u103 103),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z291,Z4250,Z6857,Z291⟩,⟨Z1356,(R Z5021 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z5559 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3093 124),Z6050,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z542,(R (R Z4506 u27 27) u91 91),Z7180,Z542⟩,⟨(R u93 Z1582 93),Z5139,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z5654 u27 27) u91 91),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z6250,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z815 80),(R Z4644 u103 103),Z7496,(R u80 Z815 80)⟩,⟨Z1834,(R Z5260 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z5737,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3706,(R Z6486 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,Z6768,(R u65 Z70 65)⟩,⟨Z1158,Z4965,(R Z7674 u88 88),Z1158⟩,⟨Z2171,Z5489,Z2171,Z2171⟩,⟨(R Z2887 u128 128),Z5859,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z340,Z4355,Z6954,Z340⟩,⟨(R u29 Z1477 29),Z5043,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z5583,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,Z6086,Z3201,Z3201⟩⟩,⟨⟨(R u44 Z575 44),Z4534,(R Z7227 u88 88),(R u44 Z575 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5163,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z5672 u27 27) u91 91) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,Z6358,Z3464,Z3464⟩⟩,⟨⟨Z883,Z4672,Z7517,Z883⟩,⟨Z1948,Z5294,Z1948,Z1948⟩,⟨Z2770,(R Z5759 u100 100),Z2770,Z2770⟩,⟨Z3773,Z6536,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,Z6808,(R u65 Z117 65)⟩,⟨(R u20 Z1208 20),(R Z4983 u103 103),Z7724,(R u20 Z1208 20)⟩,⟨Z2229,Z5517,Z2229,Z2229⟩,⟨(R Z2967 u60 60),Z5974,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4414,Z7055,(R u1 Z421 1)⟩,⟨(R u93 Z1498 93),(R (R Z5090 u27 27) u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z5607,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3268 64),Z6136,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z618,(R Z4561 u100 100),Z7285,Z618⟩,⟨(R Z1759 u100 100),Z5189,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2575,(R (R Z5697 u27 27) u91 91),Z2575,Z2575⟩,⟨Z3551,Z6412,Z3551,Z3551⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4706,Z7543,(R (R Z986 u84 84) u91 91)⟩,⟨Z1998,Z5426,Z1998,Z1998⟩,⟨Z2786,(R Z5779 u100 100),Z2786,Z2786⟩,⟨Z3852,Z6582,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,Z6660,(R u65 Z22 65)⟩,⟨(R u20 Z1008 20),Z4914,Z7597,(R u20 Z1008 20)⟩,⟨(R u72 Z2071 72),Z5455,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2837 u103 103),Z5812,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z247,(R Z4216 u100 100),Z6835,Z247⟩,⟨Z1330,Z5005,Z7804,Z1330⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z5542 u100 100),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3025 u27 27),Z6018,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z506,(R (R Z4471 u27 27) u91 91),Z7129,Z506⟩,⟨(R u93 Z1534 93),Z5123,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z5637,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z6204,Z3337,Z3337⟩⟩,⟨⟨(R Z746 u16 16),Z4602,Z7356,(R Z746 u16 16)⟩,⟨Z1822,Z5245,Z1822,Z1822⟩,⟨Z2626,Z5723,Z2626,Z2626⟩,⟨Z3647,(R Z6458 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,Z6742,(R u1 Z41 1)⟩,⟨Z1119,Z4952,(R Z7648 u88 88),Z1119⟩,⟨Z2136,(R Z5473 u103 103),Z2136,Z2136⟩,⟨Z2853,Z5838,Z2853,Z2853⟩⟩,⟨⟨Z314,Z4318,Z6874,Z314⟩,⟨Z1413,Z5027,Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6058,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4511 u27 27) u91 91),(R Z7203 u88 88),(R Z559 u91 91)⟩,⟨(R u93 Z1595 93),Z5143,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),(R (R Z5658 u27 27) u91 91),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3422,Z6262,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z819 80),Z4651,(R Z7502 u88 88),(R u80 Z819 80)⟩,⟨(R u44 Z1838 44),Z5264,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2749,Z5742,Z2749,Z2749⟩,⟨Z3726,Z6498,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4123,Z6774,(R u1 Z89 1)⟩,⟨Z1187,(R Z4969 u100 100),(R Z7679 u88 88),Z1187⟩,⟨(R Z2183 u108 108),Z5494,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2891 u88 88) u128 128),Z5868,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4366,(R Z6973 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),Z5049,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R (R Z5592 u27 27) u91 91),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3208 u128 128),Z6102,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4546,(R Z7233 u88 88),(R Z586 u16 16)⟩,⟨Z1712,(R Z5170 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R (R Z5678 u27 27) u91 91),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z6378,Z3495,Z3495⟩⟩,⟨⟨Z926,Z4680,Z7523,Z926⟩,⟨Z1963,Z5299,Z1963,Z1963⟩,⟨Z2774,(R (R Z5763 u100 100) u103 103),Z2774,Z2774⟩,⟨Z3810,Z6548,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,Z6813,(R u65 Z127 65)⟩,⟨Z1216,Z4987,Z7736,Z1216⟩,⟨(R Z2236 u108 108),(R (R (R Z5524 u27 27) u91 91) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2973 124),(R Z5982 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4422 u27 27) u91 91),(R Z7083 u88 88),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z5097,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),(R Z5613 u100 100),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3278 64),Z6148,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4565 u100 100),Z7310,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1763,Z5213,Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R (R Z5703 u27 27) u91 91),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z6420,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z992 20),Z4716,Z7559,(R u20 Z992 20)⟩,⟨Z2030,Z5432,Z2030,Z2030⟩,⟨Z2796,(R Z5785 u100 100),Z2796,Z2796⟩,⟨Z3857,Z6590,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,Z6674,(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4919,Z7624,(R u93 Z1076 93)⟩,⟨Z2083,Z5459,Z2083,Z2083⟩,⟨Z2841,(R Z5818 u103 103),Z2841,Z2841⟩⟩,⟨⟨(R Z273 u8 8),Z4226,Z6842,(R Z273 u8 8)⟩,⟨Z1344,Z5010,Z7835,Z1344⟩,⟨(R u109 Z2314 109),(R Z5547 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3031 124),Z6030,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z510,(R (R Z4486 u27 27) u91 91),Z7146,Z510⟩,⟨Z1553,(R (R Z5129 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z5642,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,Z6216,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z755 80),Z4618,Z7384,(R u80 Z755 80)⟩,⟨(R u44 Z1826 44),(R (R (R Z5250 u27 27) u91 91) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2665 124),(R Z5727 u103 103),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3675,(R Z6470 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R Z6752 u88 88),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),(R Z4956 u100 100),(R Z7655 u88 88),(R Z1142 u88 88)⟩,⟨Z2145,Z5477,Z2145,Z2145⟩,⟨(R u64 Z2857 64),Z5843,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z322 u8 8),Z4333,Z6896,(R Z322 u8 8)⟩,⟨(R u20 Z1430 20),(R Z5032 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2331 45),Z5571,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6066,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z563 u91 91),Z4518,Z7207,(R Z563 u91 91)⟩,⟨(R Z1627 u16 16),(R Z5148 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),(R (R (R Z5663 u27 27) u91 91) u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,Z6274,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4658,(R Z7507 u88 88),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1920 u103 103),(R Z5273 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z5748,Z2757,Z2757⟩,⟨Z3738,Z6510,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4142 u27 27) u91 91),Z6796,(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),Z4973,Z7692,(R Z1196 u88 88)⟩,⟨Z2187,Z5499,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z5939,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4378,(R Z6979 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),Z5056,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R (R Z5597 u27 27) u91 91),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z6118,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z596 80),(R Z4553 u100 100),Z7245,(R u80 Z596 80)⟩,⟨Z1730,Z5174,Z1730,Z1730⟩,⟨(R u113 Z2551 113),(R (R (R Z5682 u27 27) u91 91) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3527,Z6386,Z3527,Z3527⟩⟩,⟨⟨(R Z932 u84 84),Z4690,Z7531,(R Z932 u84 84)⟩,⟨Z1973,Z5308,Z1973,Z1973⟩,⟨Z2778,(R Z5769 u100 100),Z2778,Z2778⟩,⟨Z3817,Z6556,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z141,Z4183,(R Z6819 u88 88),Z141⟩,⟨(R Z1278 u27 27),(R (R (R Z4992 u27 27) u91 91) u100 100),Z7754,(R Z1278 u27 27)⟩,⟨(R Z2240 u108 108),(R (R Z5528 u27 27) u91 91),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2983 124),Z5990,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z465,Z4435,Z7087,Z465⟩,⟨(R u29 Z1506 29),(R (R Z5103 u27 27) u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z5619,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z6156,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨Z688,(R Z4570 u100 100),(R Z7320 u88 88),Z688⟩,⟨Z1787,Z5220,Z1787,Z1787⟩,⟨(R u49 Z2590 49),(R (R Z5709 u100 100) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3614,Z6432,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z996 20),Z4730,(R Z7570 u88 88),(R u20 Z996 20)⟩,⟨Z2035,Z5439,Z2035,Z2035⟩,⟨Z2807,(R Z5795 u103 103),Z2807,Z2807⟩,⟨Z3874,Z6608,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,Z6618,(R u1 Z8 1)⟩,⟨(R u20 Z1001 20),Z4907,Z7580,(R u20 Z1001 20)⟩,⟨Z2044,(R (R Z5447 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2820,Z5801,Z2820,Z2820⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4199,(R Z6825 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1307,(R (R Z4997 u27 27) u91 91),Z7772,Z1307⟩,⟨(R u44 Z2247 44),(R Z5534 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z2988 124),Z6000,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z478,Z4454,(R Z7095 u88 88),Z478⟩,⟨(R u93 Z1527 93),Z5113,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z5627 u103 103),Z2435,Z2435⟩,⟨Z3323,(R Z6186 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z708 80),(R Z4584 u100 100),(R Z7332 u88 88),(R u80 Z708 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5231,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z5715 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z6442,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4081 u100 100),(R Z6719 u88 88),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z4925 u27 27) u91 91),(R Z7637 u88 88),Z1107⟩,⟨(R u109 Z2110 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,(R Z5824 u103 103),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z287 72),Z4239,Z6851,(R u72 Z287 72)⟩,⟨Z1353,(R Z5017 u100 100),Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z5554,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3080 124),Z6038,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z533 u27 27),(R (R Z4496 u27 27) u91 91),(R Z7176 u88 88),(R Z533 u27 27)⟩,⟨(R u29 Z1568 29),(R (R Z5136 u27 27) u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5649,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z6244,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4635 u103 103),Z7492,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1831,(R (R Z5256 u27 27) u91 91),Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z5733,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3689,(R Z6480 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,Z6758,(R u65 Z67 65)⟩,⟨Z1148,Z4961,(R Z7663 u88 88),Z1148⟩,⟨Z2156,(R Z5486 u103 103),Z2156,Z2156⟩,⟨Z2869,Z5852,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z331 72),Z4343,(R Z6947 u88 88),(R u72 Z331 72)⟩,⟨(R u29 Z1473 29),Z5038,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z5579,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,Z6080,Z3158,Z3158⟩⟩,⟨⟨(R u44 Z569 44),Z4530,Z7216,(R u44 Z569 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5158,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z5668 u27 27) u91 91) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z6352,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4668,Z7513,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,Z5284,Z1943,Z1943⟩,⟨Z2764,(R Z5755 u100 100),Z2764,Z2764⟩,⟨Z3765,Z6526,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4151 u100 100),Z6803,(R u1 Z104 1)⟩,⟨Z1203,Z4980,Z7702,Z1203⟩,⟨(R u44 Z2198 44),Z5508,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2942,Z5962,Z2942,Z2942⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4396,Z7029,(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1495 93),Z5071,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z5602,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3263,Z6130,Z3263,Z3263⟩⟩,⟨⟨Z605,(R (R Z4558 u100 100) u103 103),Z7259,Z605⟩,⟨Z1737,Z5182,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R Z5693 u27 27) u91 91),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,(R Z6404 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z981,Z4702,Z7537,Z981⟩,⟨Z1984,(R Z5423 u103 103),Z1984,Z1984⟩,⟨Z2783,(R Z5775 u100 100),Z2783,Z2783⟩,⟨Z3830,Z6572,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4050,Z6654,(R u65 Z19 65)⟩,⟨(R u20 Z1005 20),(R Z4911 u100 100),Z7589,(R u20 Z1005 20)⟩,⟨(R Z2055 u8 8),(R (R Z5452 u27 27) u91 91),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2834 u103 103),Z5807,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z4210,Z6831,(R u65 Z227 65)⟩,⟨Z1321,(R Z5002 u100 100),Z7788,Z1321⟩,⟨(R u44 Z2255 44),Z5538,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z2999,Z6012,Z2999,Z2999⟩⟩,⟨⟨Z501,Z4466,(R Z7110 u88 88),Z501⟩,⟨(R u93 Z1531 93),Z5118,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),Z5632,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3327,Z6198,Z3327,Z3327⟩⟩,⟨⟨Z714,Z4595,Z7345,Z714⟩,⟨Z1819,Z5241,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z5719,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,(R Z6454 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R Z6736 u88 88),(R u1 Z38 1)⟩,⟨Z1116,Z4933,(R Z7644 u88 88),Z1116⟩,⟨(R u109 Z2122 109),(R Z5469 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,(R Z5833 u103 103),Z2850,Z2850⟩⟩,⟨⟨Z292,Z4251,Z6859,Z292⟩,⟨Z1357,Z5022,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R Z5560 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6052,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z547,(R (R Z4507 u27 27) u91 91),Z7183,Z547⟩,⟨(R u93 Z1583 93),(R Z5140 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5655 u27 27) u91 91) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z6252,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z816 80),(R Z4647 u103 103),Z7498,(R u80 Z816 80)⟩,⟨(R u44 Z1835 44),Z5261,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,Z5738,Z2731,Z2731⟩,⟨Z3707,(R Z6488 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,Z6769,(R u65 Z71 65)⟩,⟨Z1167,Z4966,(R Z7675 u88 88),Z1167⟩,⟨Z2179,Z5490,Z2179,Z2179⟩,⟨(R (R Z2888 u88 88) u128 128),Z5862,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z343,Z4356,(R Z6959 u88 88),Z343⟩,⟨(R u29 Z1483 29),Z5045,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z5586,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3205 u128 128),Z6088,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u44 Z580 44),Z4536,(R Z7228 u88 88),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5166 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z5673 u27 27) u91 91),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,Z6362,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z894 20),Z4676,Z7519,(R u20 Z894 20)⟩,⟨Z1949,Z5296,Z1949,Z1949⟩,⟨Z2771,(R Z5760 u100 100),Z2771,Z2771⟩,⟨Z3793,Z6538,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,Z6809,(R u65 Z118 65)⟩,⟨Z1210,Z4984,Z7725,Z1210⟩,⟨Z2230,Z5520,Z2230,Z2230⟩,⟨(R Z2969 u60 60),Z5976,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R Z7056 u88 88),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),Z5091,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R Z5608 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3272 64),Z6138,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4562 u100 100),Z7307,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1760 u100 100),Z5192,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2576 49),(R (R Z5698 u27 27) u91 91),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3553,Z6414,Z3553,Z3553⟩⟩,⟨⟨(R Z988 u91 91),Z4708,Z7544,(R Z988 u91 91)⟩,⟨Z1999,Z5427,Z1999,Z1999⟩,⟨Z2787,(R Z5781 u100 100),Z2787,Z2787⟩,⟨Z3854,Z6584,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4062,Z6664,(R u65 Z23 65)⟩,⟨(R u20 Z1009 20),Z4915,Z7599,(R u20 Z1009 20)⟩,⟨(R u72 Z2072 72),(R Z5456 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2838 u103 103),Z5813,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z255,Z4218,Z6836,Z255⟩,⟨Z1333,Z5006,Z7808,Z1333⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5543 u100 100) u103 103),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3026 124),Z6020,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z507,(R (R (R Z4474 u27 27) u91 91) u100 100),Z7131,Z507⟩,⟨(R u93 Z1535 93),Z5126,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z5638,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z6210,Z3339,Z3339⟩⟩,⟨⟨(R Z747 u16 16),Z4604,Z7362,(R Z747 u16 16)⟩,⟨(R u44 Z1823 44),Z5246,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,Z5724,Z2628,Z2628⟩,⟨Z3649,(R Z6460 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,Z6744,(R u1 Z42 1)⟩,⟨Z1121,Z4953,(R Z7649 u88 88),Z1121⟩,⟨(R u44 Z2138 44),Z5474,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u64 Z2854 64),Z5839,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z315,Z4326,Z6875,Z315⟩,⟨(R u20 Z1424 20),Z5028,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2328 109),Z5567,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6060,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z560,(R (R Z4512 u27 27) u91 91),Z7204,Z560⟩,⟨(R Z1604 u91 91),Z5144,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2515 113),(R (R Z5659 u27 27) u91 91),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,Z6264,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4652,(R Z7503 u88 88),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u45 Z1873 45),Z5266,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,Z5743,Z2750,Z2750⟩,⟨Z3729,Z6500,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,Z6793,(R u1 Z90 1)⟩,⟨Z1191,Z4970,(R Z7680 u88 88),Z1191⟩,⟨(R Z2184 u108 108),Z5495,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2892 u88 88) u128 128),Z5871,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4367,(R Z6974 u88 88),(R u72 Z383 72)⟩,⟨(R u93 Z1487 93),Z5050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R Z5593 u27 27) u91 91),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z6106,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z592 80),Z4547,(R Z7235 u88 88),(R u80 Z592 80)⟩,⟨Z1723,(R Z5171 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R (R Z5679 u27 27) u91 91),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,Z6380,Z3496,Z3496⟩⟩,⟨⟨Z927,Z4686,Z7525,Z927⟩,⟨Z1969,Z5301,Z1969,Z1969⟩,⟨Z2775,(R (R Z5764 u100 100) u103 103),Z2775,Z2775⟩,⟨Z3811,Z6550,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4174,Z6814,(R u65 Z128 65)⟩,⟨(R u20 Z1219 20),Z4989,Z7737,(R u20 Z1219 20)⟩,⟨(R Z2237 u108 108),(R (R Z5525 u27 27) u91 91),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2975 124),(R Z5984 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4423 u27 27) u91 91),Z7084,(R u65 Z447 65)⟩,⟨(R u29 Z1503 29),Z5098,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),(R Z5615 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3279 64),Z6150,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4566 u100 100),Z7311,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z5704 u27 27) u91 91),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3594,Z6426,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z993 20),Z4718,(R Z7567 u88 88),(R u20 Z993 20)⟩,⟨Z2031,Z5434,Z2031,Z2031⟩,⟨Z2797,(R Z5788 u100 100),Z2797,Z2797⟩,⟨Z3861,Z6592,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4074 u27 27) u91 91),Z6676,(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z4920,Z7625,(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z5460,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2842 64),(R Z5819 u103 103),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4227,Z6843,(R u72 Z276 72)⟩,⟨Z1345,Z5011,Z7844,Z1345⟩,⟨(R u109 Z2315 109),(R Z5549 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3033 124),Z6032,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z511,(R (R Z4490 u27 27) u91 91),Z7148,Z511⟩,⟨(R u29 Z1555 29),(R (R Z5131 u27 27) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z5643,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3355,Z6218,Z3355,Z3355⟩⟩,⟨⟨Z776,Z4619,Z7390,Z776⟩,⟨(R u44 Z1827 44),(R (R Z5251 u27 27) u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z5728 u103 103),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3680,(R Z6472 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,Z6753,(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z4957,(R Z7656 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2150 44),Z5480,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u64 Z2858 64),Z5845,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4334,Z6901,(R Z323 u8 8)⟩,⟨(R u124 Z1452 124),(R Z5034 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2332 45),Z5572,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6068,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4522 u103 103),Z7209,(R Z564 u91 91)⟩,⟨(R u80 Z1638 80),(R Z5150 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z5664 u27 27) u91 91) u100 100) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,Z6278,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z826 80),Z4659,(R Z7508 u88 88),(R u80 Z826 80)⟩,⟨Z1924,(R Z5275 u100 100),Z1924,Z1924⟩,⟨Z2758,Z5749,Z2758,Z2758⟩,⟨Z3739,Z6512,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4143 u27 27) u91 91),Z6797,(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),Z4975,Z7694,(R Z1197 u88 88)⟩,⟨(R Z2188 u108 108),Z5501,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2927 113),Z5954,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4383 u100 100),Z6987,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),Z5062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z5598 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u128 128),Z6120,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4554 u100 100),Z7248,(R u80 Z597 80)⟩,⟨Z1733,Z5176,Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R (R (R Z5683 u27 27) u91 91) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,Z6388,Z3528,Z3528⟩⟩,⟨⟨(R Z933 u84 84),Z4691,Z7533,(R Z933 u84 84)⟩,⟨Z1974,Z5309,Z1974,Z1974⟩,⟨Z2779,(R Z5770 u100 100),Z2779,Z2779⟩,⟨Z3818,Z6560,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4186,(R Z6820 u88 88),(R u20 Z161 20)⟩,⟨(R u93 Z1286 93),(R (R Z4993 u27 27) u91 91),Z7755,(R u93 Z1286 93)⟩,⟨Z2241,(R (R Z5530 u27 27) u91 91),Z2241,Z2241⟩,⟨(R u124 Z2984 124),Z5992,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z466,Z4442,Z7089,Z466⟩,⟨(R u29 Z1507 29),Z5104,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5620,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,Z6164,Z3317,Z3317⟩⟩,⟨⟨(R Z692 u16 16),(R Z4575 u100 100),Z7321,(R Z692 u16 16)⟩,⟨Z1788,Z5221,Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R Z5710 u100 100),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,Z6434,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z997 20),Z4731,(R Z7572 u88 88),(R u20 Z997 20)⟩,⟨Z2036,Z5441,Z2036,Z2036⟩,⟨Z2810,Z5796,Z2810,Z2810⟩,⟨Z3875,Z6610,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,Z6620,(R u1 Z9 1)⟩,⟨(R u20 Z1002 20),Z4908,Z7582,(R u20 Z1002 20)⟩,⟨Z2047,(R (R Z5448 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2822,Z5803,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z195 1),Z4202,(R Z6826 u88 88),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z4998 u27 27) u91 91),Z7782,Z1309⟩,⟨(R u44 Z2249 44),Z5535,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2990,Z6006,Z2990,Z2990⟩⟩,⟨⟨Z483,Z4455,Z7099,Z483⟩,⟨(R u93 Z1528 93),Z5114,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 Z2443 64),(R Z5628 u103 103),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3324,(R Z6187 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z709 80),(R Z4587 u100 100),(R Z7337 u88 88),(R u80 Z709 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5233,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R Z5716 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3637,Z6444,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,(R Z4082 u100 100),Z6725,Z35⟩,⟨Z1108,Z4926,(R Z7638 u88 88),Z1108⟩,⟨(R u109 Z2115 109),(R Z5466 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2847,(R Z5826 u103 103),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z288 72),Z4246,Z6852,(R u72 Z288 72)⟩,⟨Z1354,(R Z5019 u100 100),Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z5555,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3082 124),Z6046,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z534,(R (R Z4498 u27 27) u91 91),Z7177,Z534⟩,⟨(R u29 Z1569 29),(R (R Z5137 u27 27) u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z5652,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,(R Z6246 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4642 u103 103),Z7493,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u44 Z1832 44),(R Z5258 u100 100),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2714 113),Z5734,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3690,(R Z6482 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,Z6760,(R u65 Z68 65)⟩,⟨Z1154,Z4962,(R Z7664 u88 88),Z1154⟩,⟨Z2161,(R Z5487 u103 103),Z2161,Z2161⟩,⟨Z2872,Z5856,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z332 72),Z4348,Z6948,(R u72 Z332 72)⟩,⟨(R u29 Z1474 29),Z5040,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5580,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3169 64),Z6082,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z573,Z4531,Z7217,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z5670 u27 27) u91 91) u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z6354 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4670,Z7514,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1945,(R Z5287 u103 103),Z1945,Z1945⟩,⟨Z2768,(R Z5756 u100 100),Z2768,Z2768⟩,⟨Z3767,Z6534,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u100 100),(R Z6806 u88 88),(R u65 Z115 65)⟩,⟨Z1205,(R Z4981 u100 100),Z7706,Z1205⟩,⟨(R u44 Z2199 44),(R (R Z5509 u27 27) u91 91),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2946,Z5964,Z2946,Z2946⟩⟩,⟨⟨Z406,Z4402,Z7039,Z406⟩,⟨(R u93 Z1496 93),Z5072,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z5603,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3266 64),Z6132,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4559 u100 100) u103 103),Z7266,(R u80 Z608 80)⟩,⟨Z1755,Z5186,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z5694 u27 27) u91 91),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3543,Z6406,Z3543,Z3543⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4703,Z7540,(R (R Z983 u84 84) u91 91)⟩,⟨Z1987,Z5424,Z1987,Z1987⟩,⟨Z2784,(R Z5777 u100 100),Z2784,Z2784⟩,⟨Z3847,Z6578,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4051,Z6656,(R u65 Z20 65)⟩,⟨(R u20 Z1006 20),Z4912,Z7591,(R u20 Z1006 20)⟩,⟨(R Z2056 u8 8),(R (R Z5453 u27 27) u91 91),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,Z5809,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z233 65),(R Z4214 u100 100),Z6833,(R u65 Z233 65)⟩,⟨Z1327,Z5003,Z7789,Z1327⟩,⟨(R u44 Z2257 44),Z5540,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3020 u60 60),Z6014,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z504,Z4467,(R Z7112 u88 88),Z504⟩,⟨(R u93 Z1532 93),Z5121,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2476 80),Z5633,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,Z6200,Z3328,Z3328⟩⟩,⟨⟨Z722,Z4599,Z7348,Z722⟩,⟨(R u44 Z1820 44),Z5242,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),Z5720,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,(R Z6456 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,Z6738,(R u1 Z39 1)⟩,⟨Z1117,Z4935,(R Z7646 u88 88),Z1117⟩,⟨(R u109 Z2128 109),(R Z5471 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2851 64),(R Z5834 u103 103),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z298,Z4314,Z6869,Z298⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R Z5561 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6054 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z551,(R (R Z4508 u27 27) u91 91),Z7184,Z551⟩,⟨(R u93 Z1593 93),Z5141,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R (R Z5656 u27 27) u91 91),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3413,Z6254,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4648 u103 103),Z7499,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u44 Z1836 44),Z5262,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,Z5739,Z2734,Z2734⟩,⟨Z3710,Z6494,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,Z4118,Z6770,Z87⟩,⟨Z1172,(R (R Z4967 u27 27) u91 91),(R Z7676 u88 88),Z1172⟩,⟨Z2180,Z5492,Z2180,Z2180⟩,⟨(R Z2889 u88 88),Z5864,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z352 u103 103),Z4362,(R Z6971 u88 88),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),Z5046,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R (R Z5587 u27 27) u91 91),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),Z6092,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u44 Z581 44),Z4538,(R Z7230 u88 88),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5167 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z5675 u27 27) u91 91),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,Z6366,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z895 20),Z4678,Z7520,(R u20 Z895 20)⟩,⟨Z1960,Z5297,Z1960,Z1960⟩,⟨Z2772,(R (R Z5761 u100 100) u103 103),Z2772,Z2772⟩,⟨Z3794,Z6540,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,Z6810,(R u65 Z125 65)⟩,⟨(R u20 Z1212 20),Z4985,Z7733,(R u20 Z1212 20)⟩,⟨Z2232,(R (R Z5521 u27 27) u91 91),Z2232,Z2232⟩,⟨(R Z2970 u60 60),Z5978,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,Z7064,(R u65 Z440 65)⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z5610 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3273 64),Z6140,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4563 u100 100),(R Z7308 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1761 u100 100),Z5208,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2577 49),(R (R Z5700 u27 27) u91 91),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3566,Z6416,Z3566,Z3566⟩⟩,⟨⟨(R u20 Z990 20),Z4714,Z7555,(R u20 Z990 20)⟩,⟨Z2001,Z5429,Z2001,Z2001⟩,⟨Z2790,(R Z5782 u100 100),Z2790,Z2790⟩,⟨Z3855,Z6586,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4063,Z6666,(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4916,Z7606,(R u29 Z1044 29)⟩,⟨(R u72 Z2076 72),Z5457,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2839 u103 103),Z5816,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z267,Z4219,Z6839,Z267⟩,⟨Z1335,Z5007,Z7810,Z1335⟩,⟨(R u45 Z2312 45),(R Z5544 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3028 124),Z6022,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z508,(R (R Z4479 u27 27) u91 91),Z7137,Z508⟩,⟨(R u93 Z1536 93),(R (R Z5127 u27 27) u91 91),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z5639,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z6212,Z3351,Z3351⟩⟩,⟨⟨(R Z748 u16 16),Z4607,Z7364,(R Z748 u16 16)⟩,⟨Z1824,(R (R Z5247 u27 27) u91 91),Z1824,Z1824⟩,⟨(R Z2649 u60 60),(R Z5725 u103 103),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3651,(R Z6462 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,Z6748,(R u1 Z44 1)⟩,⟨Z1127,(R (R Z4954 u27 27) u91 91),(R Z7652 u88 88),Z1127⟩,⟨(R u44 Z2140 44),Z5475,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u64 Z2855 64),Z5841,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z320,(R Z4330 u100 100),Z6876,Z320⟩,⟨Z1425,(R Z5029 u103 103),Z1425,Z1425⟩,⟨Z2329,Z5568,Z2329,Z2329⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6062,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4514 u100 100),Z7205,(R Z561 u91 91)⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R (R Z5661 u27 27) u91 91),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3430,Z6270,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4654,(R Z7504 u88 88),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u109 Z1905 109),Z5267,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z5745,Z2754,Z2754⟩,⟨Z3733,Z6502,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R Z6794 u88 88),(R u1 Z91 1)⟩,⟨Z1193,(R Z4971 u103 103),Z7688,Z1193⟩,⟨(R Z2185 u108 108),Z5497,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2893,Z5875,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4374 u27 27) u91 91),(R Z6976 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),Z5052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R (R Z5594 u27 27) u91 91),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z6108,Z3211,Z3211⟩⟩,⟨⟨Z593,Z4550,Z7238,Z593⟩,⟨Z1725,Z5172,Z1725,Z1725⟩,⟨(R u113 Z2549 113),(R (R (R Z5680 u27 27) u91 91) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,Z6382,Z3503,Z3503⟩⟩,⟨⟨(R Z930 u84 84),Z4687,Z7526,(R Z930 u84 84)⟩,⟨Z1971,Z5303,Z1971,Z1971⟩,⟨Z2776,(R (R Z5767 u100 100) u103 103),Z2776,Z2776⟩,⟨Z3813,Z6552,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4175,Z6815,(R u65 Z129 65)⟩,⟨(R Z1225 u8 8),Z4990,Z7742,(R Z1225 u8 8)⟩,⟨(R Z2238 u108 108),(R (R Z5526 u27 27) u91 91),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2976 124),Z5986,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,Z4426,Z7085,Z455⟩,⟨(R u29 Z1504 29),Z5100,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z5616 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3280 64),Z6152,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4567 u100 100),Z7312,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,Z5217,Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R (R Z5707 u27 27) u91 91),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,Z6428,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z994 20),Z4719,(R Z7568 u88 88),(R u20 Z994 20)⟩,⟨Z2032,Z5437,Z2032,Z2032⟩,⟨Z2801,(R Z5791 u103 103),Z2801,Z2801⟩,⟨Z3866,Z6596,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4075 u27 27) u91 91),Z6678,(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z4922,(R Z7633 u88 88),(R u93 Z1082 93)⟩,⟨(R u45 Z2089 45),Z5462,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2843,(R Z5821 u103 103),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z277 72),Z4231,Z6845,(R u72 Z277 72)⟩,⟨Z1347,(R (R Z5013 u100 100) u103 103),Z7846,Z1347⟩,⟨(R u109 Z2316 109),(R Z5550 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z6034,Z3037,Z3037⟩⟩,⟨⟨Z512,(R (R Z4491 u27 27) u91 91),Z7165,Z512⟩,⟨(R u29 Z1556 29),(R (R Z5132 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2503 49),Z5645,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3359,Z6220,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4623 u103 103),(R Z7489 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1828,(R (R Z5252 u27 27) u91 91),Z1828,Z1828⟩,⟨Z2681,(R Z5730 u103 103),Z2681,Z2681⟩,⟨Z3682,(R Z6474 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,Z6754,(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),(R Z4958 u103 103),(R Z7657 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2151 44),(R Z5482 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2859,Z5846,Z2859,Z2859⟩⟩,⟨⟨(R Z325 u8 8),Z4336,(R Z6905 u88 88),(R Z325 u8 8)⟩,⟨(R u124 Z1455 124),(R Z5035 u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2333 45),Z5573,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6070,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z565,Z4526,Z7210,Z565⟩,⟨(R u80 Z1644 80),(R Z5152 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2521 113),(R (R (R Z5665 u27 27) u91 91) u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z6280,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4660,(R Z7509 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1936,Z5280,Z1936,Z1936⟩,⟨Z2760,Z5752,Z2760,Z2760⟩,⟨Z3741,Z6514,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,Z6798,(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),Z4977,Z7697,(R Z1198 u88 88)⟩,⟨Z2189,Z5502,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z5956,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4388,Z7004,(R u72 Z392 72)⟩,⟨(R u93 Z1492 93),Z5067,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z5599,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3259 u128 128),(R Z6122 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z599,(R Z4555 u100 100),Z7249,Z599⟩,⟨Z1734,Z5177,Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R (R (R Z5685 u27 27) u91 91) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,Z6394,Z3531,Z3531⟩⟩,⟨⟨Z934,Z4692,Z7534,Z934⟩,⟨Z1975,Z5312,Z1975,Z1975⟩,⟨Z2780,(R Z5772 u100 100),Z2780,Z2780⟩,⟨Z3821,Z6562,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4187,(R Z6821 u88 88),(R Z163 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z4994 u27 27) u91 91) u103 103),Z7759,(R u93 Z1287 93)⟩,⟨(R u44 Z2243 44),(R (R Z5531 u27 27) u91 91),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z2985 124),Z5994,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z471,Z4443,Z7091,Z471⟩,⟨(R u29 Z1508 29),(R Z5107 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z5621,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,Z6170,Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R Z4576 u100 100),Z7322,(R Z694 u16 16)⟩,⟨Z1789,Z5224,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z5711 u100 100),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z6436,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z998 20),Z4732,(R Z7573 u88 88),(R u20 Z998 20)⟩,⟨Z2038,Z5442,Z2038,Z2038⟩,⟨Z2815,Z5797,Z2815,Z2815⟩,⟨Z3878,Z6612,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32692 ok32692)
