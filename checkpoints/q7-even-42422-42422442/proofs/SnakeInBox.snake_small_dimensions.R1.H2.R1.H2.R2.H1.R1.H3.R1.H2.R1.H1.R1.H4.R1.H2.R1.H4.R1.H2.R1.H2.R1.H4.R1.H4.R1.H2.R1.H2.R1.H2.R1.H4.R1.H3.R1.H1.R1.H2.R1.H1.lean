import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s36572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783987) (lf 9002947946860493013028) (lf 57349)) (node (lf 4362313753) (lf 3416479) (lf 4362313753) (lf 4362313753)) (node (lf 499755) (lf 6641539518842936737816) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 972874286937866288) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001325703) (lf 17249067249) (lf 7969930289725995352120) (lf 92919001325703)) (node (lf 128104447385737) (lf 963877533110681628) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151792) (lf 918826693564137502) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 738665110377365512) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465171) (lf 3277089) (lf 9445831973799331790956) (lf 29139004465171)) (node (lf 131403519221927) (lf 1080987066810892384) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 8855256906177794457646) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742795) (lf 9076861010750892507148) (lf 7315742795) (lf 7315742795))) (node (node (lf 31337759301653) (lf 3178833) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702322458773) (lf 123156845821996) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854716052) (lf 1062934733606715404) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129722499121) (lf 8707601875600417259542) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1335435) (lf 17249001657) (lf 7969786164642314584102) (lf 1335435)) (node (lf 10773132750418740527108) (lf 10940039198) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575925) (lf 8264925054926368129048) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1153022670079524920) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 17248952513) (lf 1107999865461932102) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 783720904101576748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468220762355195910) (lf 7822284265248361283614) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 958565) (lf 972852292208869384) (lf 958565) (lf 958565))) (node (node (lf 99516339658901) (lf 3457325) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688749) (lf 131951596797976) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 8265042170506912530496) (lf 16040681615) (lf 16040681615)) (node (lf 15906726061) (lf 1044913185855422478) (lf 15906726061) (lf 15906726061))) (node (node (lf 5973155865) (lf 3293529) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 112162266251316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 738675560972320788) (lf 1777753) (lf 1777753)) (node (lf 141303419363505) (lf 1107967979624644630) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 9463472261) (lf 1108019664322756792) (lf 9445705834526858215462) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 14228414548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564735) (lf 9372026936926361485336) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 1044953871208480856) (lf 6510338137) (lf 6510338137))) (node (node (lf 112710479093893) (lf 3547567) (lf 1153055653616320582) (lf 112710479093893)) (node (lf 97318390292621) (lf 954862087988478004) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 963864889532268588) (lf 7047094345) (lf 7047094345)) (node (lf 7449927751) (lf 9076842994153359736840) (lf 7449927751) (lf 7449927751))) (node (node (lf 30238650343447) (lf 3424567) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 11275583518) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078755400) (lf 9372026965513663807564) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584176538450182190) (lf 6789140490831622602772) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972878684850651272) (lf 3178857) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 116561118134336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 1044920335768289302) (lf 14564384981) (lf 14564384981)) (node (lf 1990771) (lf 9076545771971115532324) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764917767) (lf 115457138711704186634616894) (lf 8781587024572645507120) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 954852741401444376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 6715398554930970476572) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 1153052356893474926) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671480971) (lf 3178773) (lf 8707908156658962727000) (lf 10671480971)) (node (lf 1433647) (lf 918844288233209928) (lf 1433647) (lf 1433647)) (node (lf 127557845983368) (lf 1008916278968844360) (lf 127557845983368) (lf 127557845983368)) (node (lf 1621353597059760200) (lf 9445525676248111906828) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118207768879239) (lf 3522881) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638579237) (lf 12886278208) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1062934733338279944) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 1107966880113016852) (lf 17114718383) (lf 17114718383))) (node (node (lf 990895282651873420) (lf 3375473) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719513) (lf 123159530176596) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 1098968479434702884) (lf 778315) (lf 778315)) (node (lf 16443662549) (lf 8707691955289546227748) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 155659) (lf 17114783959) (lf 8707836070477622345764) (lf 155659)) (node (lf 1297071879068287000) (lf 3441023) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 94905178124558540946620442) (lf 7895918115857467949080) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 1098975076504469552) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 17249067233) (lf 8707836081472738623544) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 878307491057238046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 7084333437505344225310) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 7969741112153366380552) (lf 1925283) (lf 1925283))) (node (node (lf 46731190542357) (lf 3260709) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384971431) (lf 86871619387416) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 8855301945472603127860) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 6493992582353198022670) (lf 15906726059) (lf 15906726059))) (node (node (lf 5972893719) (lf 3375445) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 100067235512366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1153006726154289164) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926083956785) (lf 6494001593950499291158) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 7158066364012550996100) (lf 17248985321) (lf 936839987327451174) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 11544059948) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 7896026202248525037592) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 127553751547974) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3187075) (lf 1071975465952673862) (lf 1155085)) (node (lf 59926403964941) (lf 918828892922937388) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 7822338308443889827870) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1107960283043250184) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136316053) (lf 3457327) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678124) (lf 94568469331996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130855844003982) (lf 9371864829330008408128) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175177933) (lf 9076770939857856561166) (lf 16175177933) (lf 16175177933))) (node (node (lf 119307280507029) (lf 3318163) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 131953475846196) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 936833944576983060) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507057856689) (lf 9002983967960930648086) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074117765) (lf 17248985325) (lf 7969822198936891752496) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 7379409283991684235292) (lf 4228309039) (lf 4228309039)) (node (lf 8657838169) (lf 1108004265991782488) (lf 8657838169) (lf 8657838169))) (node (node (lf 918820095354028164) (lf 3260681) (lf 8781623070961850581072) (lf 918820095354028164)) (node (lf 97318390243469) (lf 878307492667850806) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028745) (lf 900818892795478068) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 5534689831825006821388) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447049751) (lf 3211577) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961229026328744) (lf 100066161770526) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101206729) (lf 698139315229851656) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 8560027921910960783380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286299) (lf 3309929) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 139650862661696) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 1107970730551590934) (lf 14564384969) (lf 14564384969)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208302727) (lf 140204310388927) (lf 9002983982254581809200) (lf 11208302727)) (node (lf 92919941079177) (lf 1080971123154092056) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 7896017197248293535772) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 6789068426640514777096) (lf 942181) (lf 942181))) (node (node (lf 11745222791) (lf 3162391) (lf 9445777919608686968920) (lf 11745222791)) (node (lf 61026184060943) (lf 1144024269602144328) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246156249423882) (lf 963886879764824148) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 15638257865) (lf 1107962482066505740) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488007) (lf 3227973) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325255864341) (lf 14362673238) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385237) (lf 1153006725885853704) (lf 5973385237) (lf 5973385237)) (node (lf 70926084202605) (lf 8560262109091584475156) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 105014031999119) (lf 3195253) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 828753601303609382) (lf 1810643) (lf 1810643)) (node (lf 2007221) (lf 936838887815823396) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1204357) (lf 16577650871) (lf 9445705833427346587684) (lf 1204357)) (node (lf 303139) (lf 107214463729699) (lf 303139) (lf 303139)) (node (lf 1548443) (lf 918826693161484312) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 101165472202808) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803497552822404) (lf 141304358772929) (lf 9076861034940148318264) (lf 900803497552822404)) (node (lf 8560118009301034107016) (lf 94569275613228) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1459221260487196744) (lf 9371756724247253647390) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 8929278100447367282850) (lf 7674674271766769500168) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980732527781374738436) (lf 3211559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010555477762724118670) (lf 98966247473176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 8855337974269622157364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 7969732108252646506510) (lf 1941613) (lf 1941613))) (node (node (lf 1677893641) (lf 3539285) (lf 1677893641) (lf 1677893641)) (node (lf 31339772796967) (lf 116559910174766) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 792718756098211854) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 828744799506333718) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483101701) (lf 16443580601) (lf 1153012772662460454) (lf 2483101701)) (node (lf 99517413499013) (lf 12080930868) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559197) (lf 9371810764144247308312) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 135250333057094) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217805837) (lf 3260675) (lf 1062977062656868422) (lf 42334217805837)) (node (lf 59926672416781) (lf 878307492130979886) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 8855401012569777553438) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 6641530511650192507012) (lf 3309873) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 105563585773596) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 9371909865326282195008) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 6789077440436839301140) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094446217) (lf 3490145) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 112162400469046) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 1071941933398343700) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303419314385) (lf 6494001601647080685604) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1006706695) (lf 140753864851644) (lf 972874282441424944) (lf 1006706695)) (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341855) (lf 9371657643955939688476) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490649) (lf 1099005862830047336) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 918828892453707908) (lf 3195149) (lf 8707908152260916215888) (lf 918828892453707908)) (node (lf 103915460010125) (lf 900827140743299136) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 963870387090407478) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 6125057699778824273932) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546408279848181766) (lf 3391803) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 792718755695558664) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 7674674278363839266836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (node (lf 1405158271937331252) (lf 123158724870216) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564368585) (lf 828752501791981604) (lf 14564368585) (lf 14564368585)) (node (lf 1108019665060905138) (lf 8781442902787499622436) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 747680011046158471) (lf 1153061708313116862) (lf 9076861030542101807152) (lf 747680011046158471)) (node (lf 128104984289447) (lf 878296495806578716) (lf 128104984289447) (lf 128104984289447)) (node (lf 8657575985) (lf 7527136358968959959068) (lf 8657575985) (lf 8657575985)) (node (lf 13060808272824844976162) (lf 8559955857719852957704) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 1543675923) (lf 3326231) (lf 9445795934007196483672) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 1144026468625399884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 7527082324569524437036) (lf 1925323) (lf 1925323)) (node (lf 15638241449) (lf 8707800028486463782924) (lf 15638241449) (lf 15638241449))) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 95669054717996) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 738675560435449868) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913457) (lf 9076861015148939018260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999903581552459918) (lf 3211639) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101716973658265) (lf 139654083887216) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827019) (lf 1044926383417786406) (lf 1827019) (lf 1827019)) (node (lf 16443547829) (lf 1071946878650204196) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1204359) (lf 16577896665) (lf 9445777891021384646692) (lf 1204359)) (node (lf 1400995) (lf 10939990040) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 1080956279747117080) (lf 1466539) (lf 1466539)) (node (lf 1810637) (lf 1062950677531951160) (lf 1810637) (lf 1810637))) (node (node (lf 900812294652502148) (lf 17248952545) (lf 972891874627551302) (lf 900812294652502148)) (node (lf 11611234443) (lf 112163273637964) (lf 11611234443) (lf 11611234443)) (node (lf 1459221260487196676) (lf 8855256897381701435422) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 860261) (lf 9002839845076273135624) (lf 860261) (lf 860261))) (node (node (lf 117108257235091) (lf 3326247) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715618958) (lf 112160387203096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415695) (lf 9372026952319524274228) (lf 14027415695) (lf 14027415695)) (node (lf 13429720636300764741676) (lf 9445471634152094990350) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945329673) (lf 3178841) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424767508503) (lf 139649654702126) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363561) (lf 9445561710542689075222) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 106501) (lf 17248755897) (lf 8560262118987189125158) (lf 106501)) (node (lf 8412490009117514285188) (lf 13423108168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548469) (lf 8265042148516679974936) (lf 1548469) (lf 1548469)) (node (lf 2089183) (lf 1062963871671484496) (lf 2089183) (lf 2089183))) (node (node (lf 95118293049483) (lf 3350935) (lf 1108015258624950342) (lf 95118293049483)) (node (lf 90673421184014633310388236) (lf 918841538044854318) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745223) (lf 864785697729937452) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 8781623031379431981064) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 117658213859356) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192777) (lf 8855392030659290234956) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8559964871516177481748) (lf 1957999) (lf 1957999))) (node (node (lf 828746454143238280) (lf 3195235) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 828747553654112278) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445818464107210014928) (lf 7969741127546529169444) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1543626759) (lf 2089087) (lf 1153018270220599344) (lf 1543626759)) (node (lf 127005875364007) (lf 878288798956634136) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114341567) (lf 1144006674798854172) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441489) (lf 1108015258624950299) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1215988393071165446) (lf 3162383) (lf 8781713142954398154832) (lf 1215988393071165446)) (node (lf 8707709976289488486564) (lf 1008913531800387648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 1008911880922333248) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 7969732107153134878732) (lf 1908841) (lf 1908841))) (node (node (lf 87421443301511) (lf 3350935) (lf 87421443301511) (lf 87421443301511)) (node (lf 12282388627) (lf 139648580960286) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 972852292208517128) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 9445561709443177447444) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506572181645) (lf 3244399) (lf 121506572181645) (lf 121506572181645)) (node (lf 1405158271937314840) (lf 117661435084876) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101272217) (lf 972867689868099620) (lf 15101272217) (lf 15101272217)) (node (lf 1675403390463148084) (lf 828752496087728164) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 1188989884648439812) (lf 70927023743041) (lf 1044936275599605816) (lf 1188989884648439812)) (node (lf 97318121808009) (lf 878301993364799516) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 8855355975473992138780) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 9445399573259522048008) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3490077) (lf 9076861061328427384936) (lf 12013723795)) (node (lf 97318524510351) (lf 1144030866671910996) (lf 97318524510351) (lf 97318524510351)) (node (lf 7315529805) (lf 7822338316140471222316) (lf 7315529805) (lf 7315529805)) (node (lf 15638012073) (lf 9002983962463372509196) (lf 15638012073) (lf 15638012073))) (node (node (lf 7896026205551422750854) (lf 3293511) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217428) (lf 85221546967052) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129722695761) (lf 738672806958759958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6509813789) (lf 3342711) (lf 6509813789) (lf 6509813789)) (node (lf 12953526441) (lf 7379400274593406222360) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 1107976778201088038) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 7969930278730879074340) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 90117) (lf 16577880279) (lf 9076734923155465437220) (lf 90117)) (node (lf 6509797401) (lf 3359103) (lf 6509797401) (lf 6509797401)) (node (lf 516147) (lf 7084261376612771282968) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1044931880975925296) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 17249067233) (lf 8560226100085774745656) (lf 110511187370119)) (node (lf 101716705222793) (lf 1008913529384468508) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231119024) (lf 1080956280149770270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892515) (lf 7674584199774221926408) (lf 1892515) (lf 1892515))) (node (node (lf 46731190509587) (lf 3178789) (lf 9445840980998586548332) (lf 46731190509587)) (node (lf 131404458762415) (lf 1080987068958376032) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960662733) (lf 8855301942174068244526) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960523) (lf 6051198666989325418510) (lf 7449960523) (lf 7449960523))) (node (node (lf 48929945346069) (lf 3211601) (lf 48929945346069) (lf 48929945346069)) (node (lf 6936804533563976614036) (lf 131952938975276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1071941932861472780) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 9002749780780306956310) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 1597579) (lf 16577798361) (lf 9076590809066900946982) (lf 1597579)) (node (lf 10773348923200854310916) (lf 13087522846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575917) (lf 7379508360984463310872) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1153022668267544632) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 17248821441) (lf 1153035862406725702) (lf 13624254603)) (node (lf 1417261) (lf 878297596391964716) (lf 1417261) (lf 1417261)) (node (lf 1468229558448218118) (lf 7896071241543333707806) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7852564517) (lf 1044909887320539144) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525703317) (lf 3506477) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 139648178307096) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845455) (lf 7822338327135587500096) (lf 16040845455) (lf 16040845455)) (node (lf 130307900154029) (lf 1107963581578133518) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846089) (lf 3342681) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730988573316399126) (lf 116560312827956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 747682760227078164) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507191877809) (lf 8560226081394077073430) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10000343173) (lf 1153056760108089528) (lf 9076843010646034153510) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 14228676692) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592311) (lf 756691609286066204) (lf 4362592311) (lf 4362592311)) (node (lf 8657838173) (lf 1062968269717995608) (lf 8657838173) (lf 8657838173))) (node (node (lf 112711552835717) (lf 3178761) (lf 1153056753127964742) (lf 112711552835717)) (node (lf 130304007577771) (lf 954870335466537012) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416009) (lf 954858789789138990) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 9445777875628221857800) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607913) (lf 94568603549726) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027432137) (lf 129752774959212) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735787) (lf 738671707447132180) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269787) (lf 3211625) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 1062934734277804054) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986913395) (lf 9445480653445977653284) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4765048839) (lf 115457138711704186097745982) (lf 9445669811227397324848) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 954870333587488792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 7084333436405832597532) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564909264) (lf 1108019659154571380) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745222795) (lf 3277077) (lf 8781695132953935151192) (lf 11745222795)) (node (lf 26941189349415) (lf 963880282359513160) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044953874766045320) (lf 1080973873006903368) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621357445551800392) (lf 9445561705045130936332) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 13423149128) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385299) (lf 1071941932593037320) (lf 5973385299) (lf 5973385299)) (node (lf 9372026984762366017710) (lf 7969930269934786052116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 3457393) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526455) (lf 131955623329876) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 1107975678689460260) (lf 778267) (lf 778267)) (node (lf 16443662517) (lf 9002839860469435924516) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 9518673074317735018500) (lf 17114783927) (lf 8781623046772594769956) (lf 9518673074317735018500)) (node (lf 1297089471254331416) (lf 3473791) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1564861) (lf 8264852997332330070040) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1107982275759226928) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111941) (lf 17249067201) (lf 8781623057767711047736) (lf 110512261111941)) (node (lf 8560118009301034123428) (lf 918841536971112478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5704884297) (lf 7084360459103108497438) (lf 5704884297) (lf 5704884297)) (node (lf 1990851) (lf 792708305905909768) (lf 1990851) (lf 1990851))) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971407) (lf 11275534360) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472298815690) (lf 9371810779537410097204) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943819) (lf 6789140487533087719438) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301641) (lf 3391829) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 698140415144149006) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225898279995991999184976) (lf 6789194535126662774806) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1089541) (lf 17248985305) (lf 972868784883286054) (lf 1089541)) (node (lf 125905692598437) (lf 13087637548) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 7379562404179991855128) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 129752774836294) (lf 15101321431) (lf 15101321431))) (node (node (lf 24740957888523) (lf 3195139) (lf 1098997064119550022) (lf 24740957888523)) (node (lf 26941055082509) (lf 918841537910636588) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 7896125284738862252062) (lf 5436416071) (lf 5436416071)) (node (lf 15638241445) (lf 1152996279988043784) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3178801) (lf 99516339626117) (lf 99516339626117)) (node (lf 1369155862660497452) (lf 95667980976156) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1071978771065159822) (lf 8855392024062220468288) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177901) (lf 9445705821332718682126) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094462601) (lf 3375457) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 139650057355316) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 972862741596012564) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419347153) (lf 9445705825730765193238) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11074183301) (lf 17248919741) (lf 9076626843361478115376) (lf 11074183301)) (node (lf 100617059377319) (lf 15033983072) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 7526983236581629083676) (lf 4228309023) (lf 4228309023)) (node (lf 8657838161) (lf 1153040262265569368) (lf 8657838161) (lf 8657838161))) (node (node (lf 918828891447050372) (lf 3293449) (lf 9002983999846767853648) (lf 918828891447050372)) (node (lf 130304007577765) (lf 900827140072210486) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333810761) (lf 918833291304992820) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463))) (node (node (lf 84022336846697872777953286) (lf 3277113) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080969475564880044) (lf 105563719991326) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174948553) (lf 698140414741495816) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 9002749779680795328532) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 3342697) (lf 1302683) (lf 1302683)) (node (lf 31339772813337) (lf 112163608428616) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 1153003976569085974) (lf 119311441666201) (lf 119311441666201)) (node (lf 16577880275) (lf 7969786163542802956324) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134610055) (lf 1153061708850118878) (lf 9076770958549554233392) (lf 10134610055)) (node (lf 128104447402149) (lf 1144021517937393688) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362543153) (lf 9371756723147742019612) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 666607516339306504) (lf 942183) (lf 942183))) (node (node (lf 11745353871) (lf 3211543) (lf 8781713147352444665944) (lf 11745353871)) (node (lf 25841409253391) (lf 963882483530252364) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 1080980470076670036) (lf 1679563) (lf 1679563)) (node (lf 15638257833) (lf 1152998479011299340) (lf 15638257833) (lf 15638257833))) (node (node (lf 118208171532423) (lf 3260741) (lf 118208171532423) (lf 118208171532423)) (node (lf 64324987297813) (lf 15033761888) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 698136016963354636) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 9002983966861419020308) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 855771350710796430) (lf 3277173) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703145) (lf 139652339056726) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 91269867552806) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 972867685371658276) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335429) (lf 9372058511608756486326) (lf 8707908128071660404772) (lf 1335429)) (node (lf 319523) (lf 116561319460899) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 954855490180513816) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 936849887965347896) (lf 14832804045) (lf 14832804045))) (node (node (lf 900812293645844612) (lf 2105585) (lf 9445795916415010439224) (lf 900812293645844612)) (node (lf 1400875) (lf 107213927809068) (lf 1400875) (lf 1400875)) (node (lf 1459212463857270788) (lf 7379517371482252951582) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1876069) (lf 7969822176946659196936) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237060) (lf 3227943) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 100065759117336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472097464460) (lf 7822338320538517733428) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 8560027918612425900046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825410069) (lf 3424599) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 117659421818926) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 85221681184782) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419363565) (lf 8560117995003019984918) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 73733) (lf 16443449529) (lf 7969930279830390702118) (lf 73733)) (node (lf 125906229502117) (lf 12215148598) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581245) (lf 7527172385566955733016) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 140747891277894) (lf 1827031) (lf 1827031))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 1108013059601662022) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 900815593925050414) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 9371909846634584522782) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611172) (lf 9445669789237164769288) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7822122132367603810436) (lf 3375413) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 109961632350236) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 8855446067257749012544) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 675621312663830548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 738675561106538518) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419314353) (lf 6789149506826970382372) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1543577607) (lf 140753864720572) (lf 1044931877553094704) (lf 1543577607)) (node (lf 127005875314855) (lf 17046986878) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 774711505353801756) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 1108013062084804712) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1171471) (lf 3244301) (lf 8781695128555888640080) (lf 1171471)) (node (lf 130303739076749) (lf 918841539252813888) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 1008906383364194358) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 3473723) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 8560117993903508357140) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946329101) (lf 3342701) (lf 1946329101) (lf 1946329101)) (node (lf 11511056563710617616408) (lf 131954818023496) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311307448473) (lf 90164651393051) (lf 119311307448473) (lf 119311307448473)) (node (lf 2007157) (lf 9002803831672416895012) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1122313) (lf 1148553160883421374) (lf 9445840948013237714992) (lf 1122313)) (node (lf 101716168335497) (lf 783715955829489692) (lf 101716168335497) (lf 101716168335497)) (node (lf 96718788228421268288241712) (lf 7527172387765978988572) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 8781316786604770230280) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3375389) (lf 9076870059731589120088) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 963886881576763476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 7822230229749414133804) (lf 1663115) (lf 1663115)) (node (lf 16175145161) (lf 8781587004781436207116) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026205551489900690) (lf 3211591) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573461) (lf 98967589650476) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237781) (lf 747682759690207244) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084202545) (lf 6125057705276382412822) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 8191210140077751713934) (lf 3252619) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416622761) (lf 5829873772398985314328) (lf 12416622761) (lf 12416622761)) (node (lf 1826971) (lf 1062940781927301158) (lf 1826971) (lf 1826971)) (node (lf 16443416757) (lf 1098968476817080356) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1335431) (lf 16577896633) (lf 9076861023945032040484) (lf 1335431)) (node (lf 1466531) (lf 13087473688) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 7527046284777389129752) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1071957876786708536) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 17248952513) (lf 1044949469739221062) (lf 1138699)) (node (lf 15772000427) (lf 116561320149076) (lf 15772000427) (lf 15772000427)) (node (lf 56630687899719) (lf 9371765731446508404766) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 9076626821371245559816) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516339626131) (lf 3375405) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959233624260750) (lf 116558433779736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845521) (lf 7527136373262611120182) (lf 16040845521) (lf 16040845521)) (node (lf 16175177963) (lf 7969822180245194080270) (lf 16175177963) (lf 16175177963))) (node (node (lf 48932092846101) (lf 3211609) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424633258023) (lf 100067638165556) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068054) (lf 1062934733740933134) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 132507192074449) (lf 936831191234428950) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2483200005) (lf 15638143161) (lf 8707836071577133973542) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 13423370312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12684992669) (lf 8265060162915189489688) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 1098992668690514000) (lf 1826975) (lf 1826975))) (node (node (lf 112710479093899) (lf 3449251) (lf 1153051255569743942) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 1080971124630487086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964745) (lf 900814494748966956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 9002983960264349253640) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309060) (lf 3506485) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 123155772080156) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513262256791060552) (lf 8265105227498765598796) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826572574827) (lf 9445408587055846572052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 972861642219094152) (lf 3260771) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 139650191573046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 85222218055702) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445818464107210014896) (lf 8560036937906308562980) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2617368583) (lf 70927023792239) (lf 7969930285327948841008) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 92369177567256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 6420241642551826022428) (lf 12819292335) (lf 12819292335)) (node (lf 9445746397716005191888) (lf 1108015261108060268) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1215997189164187654) (lf 3211535) (lf 9076861048134287851600) (lf 1215997189164187654)) (node (lf 8707655931444491223180) (lf 1080971125838446656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127557846040777) (lf 918844286421270600) (lf 127557846040777) (lf 127557846040777)) (node (lf 13282160193960349040712) (lf 8560027917512914272268) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985504407) (lf 3375425) (lf 100615985504407) (lf 100615985504407)) (node (lf 16308953267) (lf 11544100908) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 972862740790706184) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 936830091722801172) (lf 17114718439) (lf 17114718439))) (node (node (lf 846763051944411276) (lf 3285391) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974313) (lf 123158993305676) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564270233) (lf 1044925283906158628) (lf 14564270233) (lf 14564270233)) (node (lf 13724904574675183108148) (lf 7674674287159932289060) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9740205143286557491204) (lf 70927023611969) (lf 1062950674377523256) (lf 9740205143286557491204)) (node (lf 128104984289445) (lf 878307490923020316) (lf 128104984289445) (lf 128104984289445)) (node (lf 869299194305118384) (lf 7896161312436369653788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 6789077433839769534472) (lf 1876131) (lf 1876131))) (node (node (lf 14161207443) (lf 3522845) (lf 9445840978799563292776) (lf 14161207443)) (node (lf 131403519221931) (lf 1008923977362178134) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448781) (lf 7822230230848925761582) (lf 5436448781) (lf 5436448781)) (node (lf 8855486620552901755048) (lf 9076770938758344933388) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 936833944040112140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 7674584207470803320854) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 4362330137) (lf 3449251) (lf 4362330137) (lf 4362330137)) (node (lf 12953526425) (lf 7526974227183351070744) (lf 12953526425) (lf 12953526425)) (node (lf 999920077649821850) (lf 828759098861748272) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 13798732086116386390102) (lf 8560226089090658467876) (lf 13798732086116386390102) (lf 13798732086116386390102)))))) (node (node (node (node (node (lf 155653) (lf 16577880247) (lf 9445669804630327558180) (lf 155653)) (node (lf 6510092317) (lf 3383707) (lf 6510092317) (lf 6510092317)) (node (lf 516139) (lf 7379409281792660979736) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 1062946279485440048) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261111943) (lf 17249067201) (lf 9445669815625443835960) (lf 110512261111943)) (node (lf 128104984289417) (lf 1080971123422527516) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620096901296) (lf 6420241643651337650206) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990891) (lf 7969732104954111623176) (lf 1990891) (lf 1990891))) (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 131403519221903) (lf 1144046259834699888) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301325) (lf 7896161322331974303790) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 6051207674188580175886) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910025) (lf 3244369) (lf 1677910025) (lf 1677910025)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 1098963530625744908) (lf 52232775720983) (lf 52232775720983)) (node (lf 70926084153393) (lf 9076536757075279380502) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1335443) (lf 16577798329) (lf 7969822193439333613606) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1376419) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575901) (lf 7822230218754297856024) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 114359611818054) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 141303419248833) (lf 1044953867785797702) (lf 11476787339)) (node (lf 26941055131661) (lf 878307491996762156) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736550504451858438) (lf 8855301933377975222302) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 827429) (lf 1062924286098456584) (lf 827429) (lf 827429))) (node (node (lf 99516071190661) (lf 3359023) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446957) (lf 86871887822876) (lf 62126769446957) (lf 62126769446957)) (node (lf 130856783577290) (lf 7896125303430559924288) (lf 130856783577290) (lf 130856783577290)) (node (lf 16175177957) (lf 1152999578522927118) (lf 16175177957) (lf 16175177957))) (node (node (lf 84122774184073) (lf 3359067) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 792718756500865044) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419347177) (lf 9445669796933746163734) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11074084997) (lf 1153055660596461752) (lf 9076861025044543668262) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 14362001443) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 6420178592157042720796) (lf 4362592303) (lf 4362592303)) (node (lf 70925010280529) (lf 1071975468972752984) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 112711552966797) (lf 3211529) (lf 8560262142076933308496) (lf 112711552966797)) (node (lf 95119232770189) (lf 1080971125033140276) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047159881) (lf 1008901985317683246) (lf 7047159881) (lf 7047159881)) (node (lf 7986798663) (lf 9076861008551869251592) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447000599) (lf 3522871) (lf 47832447000599) (lf 47832447000599)) (node (lf 864788446912544936) (lf 95668115193886) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101206733) (lf 698134917183275016) (lf 15101206733) (lf 15101206733)) (node (lf 16175194347) (lf 7674584206371291693076) (lf 16175194347) (lf 16175194347))) (node (node (lf 237595) (lf 3228009) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 123158187999296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1071941933532561430) (lf 15101272279) (lf 15101272279)) (node (lf 16577896691) (lf 6789194542823244169252) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9597689991) (lf 115457101795695841518534718) (lf 8560262124484747264048) (lf 9597689991)) (node (lf 97318121824421) (lf 1008895936929988632) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325151) (lf 6715425576528734748700) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214430691536) (lf 5534689829625983565832) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96217938911367) (lf 3293461) (lf 9003056061838852423768) (lf 96217938911367)) (node (lf 26941189316623) (lf 963880284506996808) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874766045320) (lf 954875282463555660) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621357445551784008) (lf 972854491232124940) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 13691584588) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433491) (lf 1098963530357309448) (lf 7852433491) (lf 7852433491)) (node (lf 1974385) (lf 8560226080294565445652) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 139652204838996) (lf 101717107875993) (lf 101717107875993)) (node (lf 104576584825608356753915930) (lf 1153011674963247140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007269) (lf 9076626836764408348708) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1106053) (lf 16577781975) (lf 9002983975657512042532) (lf 1106053)) (node (lf 1297089473536049176) (lf 3506559) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1548467) (lf 783718704340123672) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1153018270220419099) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261243017) (lf 141304358904033) (lf 9445705844422462865464) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 1008913529518686238) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167980549) (lf 7527082316872943042590) (lf 5167980549) (lf 5167980549)) (node (lf 1990819) (lf 7969786148149640167432) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 3326245) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458746023) (lf 94568200896536) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769868) (lf 7527172400960118521908) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943787) (lf 738668408912248846) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945346057) (lf 3473749) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424645268) (lf 109962840309806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 111225898279995991998988336) (lf 7969786155846221561878) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 872488965) (lf 17248985273) (lf 1044926379994955814) (lf 872488965)) (node (lf 99517145063557) (lf 11678277678) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559221) (lf 7527136356769936703512) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 130852286480454) (lf 1843423) (lf 1843423))) (node (node (lf 42333143932939) (lf 3219847) (lf 1108004263508508742) (lf 42333143932939)) (node (lf 59926672416805) (lf 1008913530458210348) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973286983) (lf 8855355976573503766558) (lf 5973286983) (lf 5973286983)) (node (lf 16443613413) (lf 7969930263337716285448) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670533) (lf 3211569) (lf 117108525670533) (lf 117108525670533)) (node (lf 1369155863667154990) (lf 98966515908636) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130856783577230) (lf 9371900858127027437632) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507057627309) (lf 9076842997451894620174) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280507017) (lf 3408225) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 1044920335634071572) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419347121) (lf 9076843001849941131286) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 738671712145571973) (lf 16443613405) (lf 9445561724836340236336) (lf 738671712145571973)) (node (lf 96218610196615) (lf 16107044899) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341879) (lf 7822131141761518780444) (lf 8523341879) (lf 8523341879)) (node (lf 106390194929471084095537232) (lf 1062977065811017832) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 918828892453707914) (lf 3326217) (lf 9076770976141740277840) (lf 918828892453707914)) (node (lf 103915728511117) (lf 954870335600754742) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852041) (lf 1008905283852566580) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 7674512144379207122956) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517438318590189256710) (lf 3309881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080969475564880040) (lf 109961766567966) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16175079633) (lf 738675560167014408) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 9076536755975767752724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269907) (lf 3195245) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 116561655005256) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384921) (lf 747687708499165220) (lf 14564384921) (lf 14564384921)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208351879) (lf 1153061708850118846) (lf 9445705840024416354352) (lf 11208351879)) (node (lf 101716705222823) (lf 878288799225069596) (lf 101716705222823) (lf 101716705222823)) (node (lf 70922862534705) (lf 7527091322972686172188) (lf 70922862534705) (lf 70922862534705)) (node (lf 843811) (lf 7674512142180183867400) (lf 843811) (lf 843811))) (node (node (lf 783713206178758790) (lf 3277079) (lf 9003074076237361938520) (lf 783713206178758790)) (node (lf 61026049810471) (lf 1008918479804039244) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 1008923975550238806) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 7969930265536739541004) (lf 16175145189) (lf 16175145189))) (node (node (lf 118209782210711) (lf 3293509) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337364) (lf 16107503728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 698139315498287116) (lf 7852433429) (lf 7852433429)) (node (lf 70926084202601) (lf 9445705824631253565460) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 999886538786652302) (lf 3309941) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288703129) (lf 131956428636256) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 936839992360697894) (lf 1810587) (lf 1810587)) (node (lf 16443416757) (lf 1044925280483328036) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597573) (lf 17249001717) (lf 8781695104366632828964) (lf 1597573)) (node (lf 1351843) (lf 117660831105059) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 963862689435271192) (lf 1564843) (lf 1564843)) (node (lf 1810645) (lf 972878684984377400) (lf 1810645) (lf 1810645))) (node (node (lf 7379454317793297612932) (lf 2105569) (lf 9445804923614265196600) (lf 7379454317793297612932)) (node (lf 3154485291) (lf 95668786282531) (lf 3154485291) (lf 3154485291)) (node (lf 1459221259950292996) (lf 7527091324072197799966) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657363) (lf 3260711) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781442908838841073806) (lf 105563317338136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472298815628) (lf 7896161325630509187124) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13429734148749317144620) (lf 8781388847497343172622) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5972893717) (lf 3490135) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101266) (lf 936833944174329870) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 132507192107217) (lf 8707691947592964833302) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1409392645) (lf 17248887001) (lf 8707800042780114944038) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 12886237248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 7822320290746845429784) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 972891879123910736) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 1153049056546455622) (lf 9887797112474035109892)) (node (lf 90671650296583557193433100) (lf 900827139535339566) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 9372026940224896368670) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309074) (lf 3391797) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 112160655638556) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 8855392028460266979400) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906480301) (lf 7674521155976508391444) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007061) (lf 3539297) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418967) (lf 117659958689846) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210438565960) (lf 747682760361295894) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 132506789224625) (lf 747687702794911780) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2617319431) (lf 140753327849660) (lf 1098975073886847024) (lf 2617319431)) (node (lf 127004935774343) (lf 17047249022) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575599) (lf 819747501627588636) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 1071986464089030764) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 25840603750411) (lf 3293453) (lf 9076843033735778336848) (lf 25840603750411)) (node (lf 130304812884109) (lf 954870336271843392) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013001) (lf 900825489865244736) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 738667309400621068) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834835) (lf 3506491) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 85221278531592) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 9002839851673342902292) (lf 17114718443) (lf 17114718443))) (node (node (lf 85837127663780156267462668) (lf 3162479) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405154423445291032) (lf 139651399532616) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564368537) (lf 90170355925028) (lf 14564368537) (lf 14564368537)) (node (lf 1675403390463279188) (lf 9076590807967389319204) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1188963496369373188) (lf 2105473) (lf 936849882932101176) (lf 1188963496369373188)) (node (lf 128105521160359) (lf 878297595318222876) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691389105) (lf 9371846795140289593372) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3391773) (lf 9445804941206451241048) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 1008922877850550356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 8855301941074556616748) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 9445669791436188024844) (lf 16175145129) (lf 16175145129))) (node (node (lf 7896026202252887867526) (lf 3227975) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 100067101294636) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 792718755963994124) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856716849) (lf 6493992586751244533782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080612377) (lf 3277175) (lf 2080612377) (lf 2080612377)) (node (lf 12416622745) (lf 6420169582758764707864) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1071947981182058534) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1107975676206039076) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1597575) (lf 17249001705) (lf 9445795905419894161444) (lf 1597575)) (node (lf 1351717) (lf 10940022812) (lf 1351717) (lf 1351717)) (node (lf 1400987) (lf 6641611576436974796824) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 1107986673805738040) (lf 1810589) (lf 1810589))) (node (node (lf 1006739467) (lf 17248821441) (lf 1062963868517138502) (lf 1006739467)) (node (lf 11745452171) (lf 117660831776854) (lf 11745452171) (lf 11745452171)) (node (lf 47833655336967) (lf 7379562407478526738462) (lf 47833655336967) (lf 47833655336967)) (node (lf 893029) (lf 9445561702846107680776) (lf 893029) (lf 893029))) (node (node (lf 117108525670547) (lf 3391789) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 117657945423896) (lf 1450033) (lf 1450033)) (node (lf 14966988943) (lf 8855355989767643299894) (lf 14966988943) (lf 14966988943)) (node (lf 132507057873069) (lf 9445561706144642564110) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825410057) (lf 3227993) (lf 3825410057) (lf 3825410057)) (node (lf 65424633159703) (lf 105565196386356) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101206) (lf 1071941932995690510) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507192074417) (lf 972859988790263830) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 172037) (lf 1153056760913526968) (lf 9002983976757023670310) (lf 172037)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548461) (lf 8265096191712208519192) (lf 1548461) (lf 1548461)) (node (lf 17114587295) (lf 1107999867945271376) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835723) (lf 3482023) (lf 1108016358136594502) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 819754099167117364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 918828893258481708) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 9076770936559321677832) (lf 7047274535) (lf 7047274535))) (node (node (lf 1237015) (lf 3359031) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 131951865233436) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271052884082760) (lf 8855401037858544992332) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 6125057704176870785044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972878684850667668) (lf 3309923) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 109964048269376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 936833944711200790) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445818464106941382832) (lf 8707610890496253411364) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4764852231) (lf 115457138711704186634747998) (lf 8560226095687728234544) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 878307490654584856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 7527046286976412385308) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 1108015258960576620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1215997190170861574) (lf 3244303) (lf 9445795929609149972560) (lf 1215997190170861574)) (node (lf 8707709976289488486540) (lf 1144021520621748288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118761216090248) (lf 954873083440300104) (lf 118761216090248) (lf 118761216090248)) (node (lf 1621357445551800420) (lf 9445471633052583362572) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118208171548823) (lf 3408193) (lf 118208171548823) (lf 118208171548823)) (node (lf 8929043885775664726162) (lf 11678318638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 972852294557827080) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 972858889278636052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990878240020267148) (lf 3309935) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416639157) (lf 131955086458956) (lf 12416639157) (lf 12416639157)) (node (lf 8265118743802991411352) (lf 1062939682415673380) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1675403389523623988) (lf 7969822192339821985828) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1188989885655097350) (lf 70926084087873) (lf 1107986671322316856) (lf 1188989885655097350)) (node (lf 101716168319113) (lf 918841536836894748) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933595545776) (lf 819747501761806366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 675614715594063880) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3178785) (lf 9076870070726705397868) (lf 7748434236364146507923)) (node (lf 105015240155303) (lf 1080981571400237142) (lf 105015240155303) (lf 105015240155303)) (node (lf 7315496973) (lf 7084369475098456277038) (lf 7315496973) (lf 7315496973)) (node (lf 1925227) (lf 9445705820233207054348) (lf 1925227) (lf 1925227))) (node (node (lf 1677910037) (lf 3293515) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109332) (lf 972862741059141644) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084186193) (lf 7969732112650693017622) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6509813785) (lf 3187075) (lf 6509813785) (lf 6509813785)) (node (lf 12416524441) (lf 756691609017630744) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 96767425691696) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386390070) (lf 8707800041680603316260) (lf 13798732086116386390070) (lf 13798732086116386390070)))))) (node (node (node (node (node (lf 90119) (lf 17114783975) (lf 8560262117887677497380) (lf 90119)) (node (lf 6510092313) (lf 3408255) (lf 6510092313) (lf 6510092313)) (node (lf 417835) (lf 7526983234382605828120) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1071953478740197424) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325701) (lf 17249067249) (lf 8560262128882793775160) (lf 92919001325701)) (node (lf 128105521160329) (lf 878296495940796446) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 6641611579735509680158) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 747672309632122888) (lf 1925315) (lf 1925315))) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 96218744414351) (lf 85772107743256) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 6125057700878335901710) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410071) (lf 3342673) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1107970729880502284) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129454063665) (lf 9445471638550141501462) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597587) (lf 16577667257) (lf 9445561719338782097446) (lf 1597587)) (node (lf 99517413531813) (lf 1597608) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 7379517368183718068248) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 118757658394694) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3162371) (lf 1062968266563715142) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 900827139401121836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387742214) (lf 9371810767442782191646) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906709733) (lf 1098953083654291464) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235077) (lf 3408175) (lf 117108257235077) (lf 117108257235077)) (node (lf 1369129474381430828) (lf 11275567132) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122059750981774) (lf 8855355995265201438784) (lf 122059750981774) (lf 122059750981774)) (node (lf 132507057823917) (lf 8560262105793049591822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715094462613) (lf 3391835) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 123157382692916) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 85222083837972) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507057856721) (lf 8560262110191096102934) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000375941) (lf 1040507) (lf 828759093157494832) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 14362894422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523358271) (lf 7084261378811794538524) (lf 8523358271) (lf 8523358271)) (node (lf 6510288977) (lf 1098997066737025112) (lf 6510288977) (lf 6510288977))) (node (node (lf 774704907278172292) (lf 3227913) (lf 8707836094666878156880) (lf 774704907278172292)) (node (lf 130303739125901) (lf 1144021519816441908) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973286921) (lf 864790095776448564) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 6051171644292049518604) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832446984211) (lf 3178809) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320616) (lf 98966650126366) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16174948557) (lf 698136016694919176) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 7969732111551181389844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253979) (lf 3260777) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 131954281152576) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 1098963531296833558) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443662547) (lf 792723699068698660) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10134560903) (lf 141304358953199) (lf 8707836077074692112432) (lf 10134560903)) (node (lf 101716168335525) (lf 1008913529116033048) (lf 101716168335525) (lf 101716168335525)) (node (lf 9371810785588483047582) (lf 7822230220953321111580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843877) (lf 6051198663690790535176) (lf 843877) (lf 843877))) (node (node (lf 10671480967) (lf 3326229) (lf 9076843038133824847960) (lf 10671480967)) (node (lf 61026184060967) (lf 1080973874818842696) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 1080976072030158924) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 1044912086343794700) (lf 16175145191) (lf 16175145191))) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864357) (lf 14228455508) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852466261) (lf 1107970729612066824) (lf 7852466261) (lf 7852466261)) (node (lf 62129856946281) (lf 9445669795834234535956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563215) (lf 3178869) (lf 2080563215) (lf 2080563215)) (node (lf 12416639145) (lf 123159664394326) (lf 12416639145) (lf 12416639145)) (node (lf 1827037) (lf 792724804284579878) (lf 1827037) (lf 1827037)) (node (lf 2007253) (lf 9445561718239270469668) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1138821) (lf 16577781943) (lf 9076770951952484466724) (lf 1138821)) (node (lf 1297089473536032792) (lf 3539327) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548459) (lf 900812294651969560) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1153018272033013808) (lf 1843421) (lf 1843421))) (node (node (lf 756688309476966532) (lf 141304358904001) (lf 9076843020541638803512) (lf 756688309476966532)) (node (lf 8560118009301034123400) (lf 1080971123556745246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5704851461) (lf 8855247890182446678046) (lf 5704851461) (lf 5704851461)) (node (lf 1597603) (lf 828737102924939272) (lf 1597603) (lf 1597603))) (node (node (lf 83417800140907063963435012) (lf 3162407) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 95667712540696) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697804) (lf 7896107282434980642868) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1071986469458493610) (lf 7674584203072756809742) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48932092846103) (lf 3490133) (lf 48932092846103) (lf 48932092846103)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 747682759824424974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225898279994892218925104) (lf 9076590800270807924758) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1409359877) (lf 16443580633) (lf 1107976775717666854) (lf 1409359877)) (node (lf 125905424130181) (lf 13087653934) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559213) (lf 8855301930079440338968) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 134150821412934) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217674763) (lf 3227907) (lf 1153040260453302342) (lf 42334217674763)) (node (lf 33538393350157) (lf 1080971124496269356) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 8855392005370522796062) (lf 7047028807) (lf 7047028807)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3244337) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369155863667154988) (lf 100066027552796) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130856783528078) (lf 8855401031261475225664) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906676941) (lf 9076861011850404134926) (lf 15906676941) (lf 15906676941))) (node (node (lf 119309428007063) (lf 3473761) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 1062934734143586324) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057660081) (lf 9076861016248450646038) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1105927) (lf 140753864851676) (lf 936845484885590064) (lf 1105927)) (node (lf 127005338443943) (lf 16107462768) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341871) (lf 8855148809891132719132) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179345) (lf 1071984265065775208) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980775231620) (lf 3178765) (lf 9445705857616602398800) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1080971125167358006) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 900819992307105846) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 6051207673089068548108) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546404981246148614) (lf 3359035) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080969475564863656) (lf 112160789856286) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898653896) (lf 747682759421771784) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 828743699994705940) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 3244397) (lf 1269899) (lf 1269899)) (node (lf 35737953542169) (lf 117661166649416) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 792723704772952100) (lf 15101272277) (lf 15101272277)) (node (lf 16309182643) (lf 8707655926492527198244) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208417415) (lf 1153061708849987774) (lf 9076843016143592292400) (lf 11208417415)) (node (lf 97318121824393) (lf 92369916755996) (lf 97318121824393) (lf 97318121824393)) (node (lf 8657575993) (lf 7379562406379015110684) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 7969660047360073564168) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3293463) (lf 9076861052532334362712) (lf 1204243)) (node (lf 61026049777679) (lf 1080976073842098252) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 7527055302971760164908) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 8560226075896518934540) (lf 15638241481) (lf 15638241481))) (node (node (lf 6715326495144419672198) (lf 3342661) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740197) (lf 17047027838) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 698140415009931276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 9076843000750429503508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459926) (lf 3162487) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526453) (lf 139653010145376) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 972868789379727398) (lf 1827027) (lf 1827027)) (node (lf 16443547861) (lf 1062939679261245476) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1138823) (lf 16577896681) (lf 9076843009546522525732) (lf 1138823)) (node (lf 1368227) (lf 10200834072) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 1008898685709058072) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1044936279022436408) (lf 14832803997) (lf 14832803997))) (node (node (lf 900812294652502150) (lf 2105537) (lf 9445831945212029468728) (lf 900812294652502150)) (node (lf 11745468587) (lf 109964250382408) (lf 11745468587) (lf 11745468587)) (node (lf 1459221260487163908) (lf 7896026205547059920926) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7852597349) (lf 8781478916191355863048) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516071190675) (lf 3309863) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651726) (lf 109961363914776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730827) (lf 9371900851529957670964) (lf 16040730827) (lf 16040730827)) (node (lf 110016382146554406048989228) (lf 9076536752677232869390) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 31337759285257) (lf 3539287) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 131953073193006) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878962176150) (lf 972862741193359374) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 132507192107185) (lf 8781478923887937257494) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483134469) (lf 17248886969) (lf 9445669805729839185958) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 13087801408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058205) (lf 7896107267041817853976) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1044949473161969744) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797121270128132100) (lf 3326211) (lf 1099008059235991622) (lf 9887797121270128132100)) (node (lf 90673421238059478307651620) (lf 918829992434565166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 810742502201393196) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 8707836055084459556872) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230218758660702340) (lf 3424565) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 116558702215196) (lf 106114751783081) (lf 106114751783081)) (node (lf 62128917192781) (lf 8265105225299742343240) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 7969669061156398088212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119309428007049) (lf 3162467) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565912) (lf 792718756635082774) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303419117745) (lf 7674593222366639472676) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4764803079) (lf 134156258083004) (lf 1107982273275805744) (lf 4764803079)) (node (lf 100617059360903) (lf 878287699444989976) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 918826693429919772) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 1099008061853302892) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9961448981879698046982) (lf 3326221) (lf 9445777915210640457808) (lf 9961448981879698046982)) (node (lf 6936768500368374268044) (lf 963877535526600768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 954868685393788992) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365787996326) (lf 7674584201973245181964) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 118207768879251) (lf 3522875) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 936833943771676680) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 9076626827968315326484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386137229) (lf 3211631) (lf 103914386137229) (lf 103914386137229)) (node (lf 1405158271937331224) (lf 116561923440716) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272265) (lf 90168208441380) (lf 15101272265) (lf 15101272265)) (node (lf 1675403390463279156) (lf 9445525689442251440164) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 9740205143286557491204) (lf 70927023743073) (lf 972878680487936056) (lf 9740205143286557491204)) (node (lf 128104447402121) (lf 878300893853155356) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 7822338307344378200092) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 9076464691784659927048) (lf 1990885) (lf 1990885))) (node (node (lf 14161191059) (lf 3473693) (lf 9445831962804215513176) (lf 14161191059)) (node (lf 97318524510375) (lf 1080980471888609364) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448843) (lf 7527172396562072010796) (lf 5436448843) (lf 5436448843)) (node (lf 132506789159081) (lf 8560262104693537964044) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7896026205551489900678) (lf 3260743) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 105564659515436) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854716114) (lf 828747552983023628) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084186217) (lf 6789140491931134230550) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4362330141) (lf 3309943) (lf 4362330141) (lf 4362330141)) (node (lf 106115288604825) (lf 7084252369413516525592) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 1098969578946330662) (lf 1728667) (lf 1728667)) (node (lf 69826975260759) (lf 1153011673150832676) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1204363) (lf 17249001689) (lf 6789194543922755797030) (lf 1204363)) (node (lf 55528894341157) (lf 13087506460) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295240175770) (lf 7379481339386699038744) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 1153022668266995739) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 17248952545) (lf 1098992666072973382) (lf 9597722763)) (node (lf 15772016811) (lf 123158389915744) (lf 15772016811) (lf 15772016811)) (node (lf 1468229559387750471) (lf 7527136360068471586846) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7315693605) (lf 936823494653034504) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657349) (lf 3440941) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622125) (lf 123155503644696) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 8855401025763917086774) (lf 16040730767) (lf 16040730767)) (node (lf 15906726093) (lf 972855590743752718) (lf 15906726093) (lf 15906726093))) (node (node (lf 5972893705) (lf 3277145) (lf 5972893705) (lf 5972893705)) (node (lf 93696104730989123407855654) (lf 109963242962996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1098963530759962638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363537) (lf 1044917583901933590) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 303109) (lf 1153056760913395896) (lf 9076770953051996094502) (lf 303109)) (node (lf 1368103) (lf 13691805772) (lf 1368103) (lf 1368103)) (node (lf 1548445) (lf 8265105198911463276568) (lf 1548445) (lf 1548445)) (node (lf 1843297) (lf 1153035864219058256) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3514795) (lf 1153052355081388102) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 878307492533633076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973352521) (lf 954857690277511212) (lf 5973352521) (lf 5973352521)) (node (lf 7986864231) (lf 9445705818034183798792) (lf 7986864231) (lf 7986864231))) (node (node (lf 17044108140563) (lf 3408183) (lf 17044108140563) (lf 17044108140563)) (node (lf 132503030833321) (lf 139648446742556) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271053890756680) (lf 8855446073854818779212) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 6493992585651732906004) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972878684850667656) (lf 3342691) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 112163071557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 972862741730230294) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445818463007429755056) (lf 8781397866791225835556) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2617434119) (lf 115457138711704186634747966) (lf 8707800048277673082928) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 918841536568459288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325175) (lf 8855211860285916020764) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942040) (lf 1099009161364930670) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938911371) (lf 3260687) (lf 9445831958406169002064) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 918844280247222307) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127557309112456) (lf 963880282695057480) (lf 127557309112456) (lf 127557309112456)) (node (lf 13282160193960349040712) (lf 7969786150348663422988) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615582834823) (lf 3506497) (lf 100615582834823) (lf 100615582834823)) (node (lf 1482805) (lf 12080971828) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1044920334828765192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 1044916484390305812) (lf 16040911023) (lf 16040911023))) (node (node (lf 990895282651873428) (lf 3342703) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719529) (lf 139651667968076) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 1071946881670430756) (lf 778333) (lf 778333)) (node (lf 2007283) (lf 8560118002699601379364) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1188989885655097348) (lf 2105599) (lf 1153022668267110456) (lf 1188989885655097348)) (node (lf 128105521160357) (lf 954870333855924252) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151800) (lf 900812295054622750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8559964864919107715080) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3244321) (lf 9076897092324469669996) (lf 1220629)) (node (lf 97318524477583) (lf 1144031966183538774) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 7896026214343152943150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 9076842996352382992396) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 3490125) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 1044920335097200652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186161) (lf 8560027923010472411158) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6510092319) (lf 3219847) (lf 6510092319) (lf 6510092319)) (node (lf 499763) (lf 6420178589958019465240) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 936845489918836784) (lf 6510321749) (lf 6510321749)) (node (lf 13798700558169410289718) (lf 8781587017975575740452) (lf 13798700558169410289718) (lf 13798700558169410289718)))))))
set_option maxRecDepth 524288 in
private def p36572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125a947d1f506594a3637c84e28b3b25644bd84a28b37166c2f7859ca517002406c5289807a4a1e2b48496a50b053c002807aa5071a643705281894a05349318976a4ff162461b527d8d8a1634252527ba4aa015c4e4927980f649de4d488ca878706b4033809487830f0420983c2a4eb010491b527380b2079c0a651c184224702938c17500220242937c21305ca091406b926d922649ae4f988dca4d30044006816ea4cf00340b852658d7a017c123526393b623b21c6c28709b202621c4c38d081a0e22930c6330b29497e0ae86370b3149762a6862d0cc11fee33887fb137227fc4f8525b8c721d3c435515f88c6457a0bbc041011e005c065417382ee00640b951979016465a92cc215009208d292bc4eb0a4d490e0798130a24b175c92149e5803e02ec892492193ca248292ac6bb0dc1494e14a82f4a4a31c143b141f18822102c31881f0a49f2254331524d81c200a2925c45d08c2098a8dec3672379492622d83ba8d1b1a34014524781e605c2922c6730cea1d8a921c8a30cc5446617a8847223149068c083d8a46b25644e5491da46a247291fc6e111522702111c211006e0acc111523d81e604da91dc09f01d948e631985faa46f027c06552359402281a89cc1cb227217ea919c21724631b54131522f8bce17ac292522d87f2120a0f7c63b03dd48ae20784150ccb0cf424046638cca179c3315229941e255e204896312ad489e1d08a09128327ec4a0516188c245820f0c1c903c148961fc847aa447027c0645221839e0724064521f93fe27a290ec219053200a290dc8670ec5486625191e500f9485e02b91e8a42b0e5c123521385ca2e2a908c45508f5483e02b803123d1483646188a9915225c4251520b80361a42904c6c90945481e03184a4a40b2424901c9db13d5480610b86d30d2147fe12391fda23a230a2c8c0fb0b22157a8fdc2730da601a412f51f980f2241648291f793fe23128fac9c5125f27cc49751f38dbe47c612291efa23a27028f6c9fd125547ae8eb8980a3d3128c8f3c07923cb25c44fe88c2a3c72c9c0fc8b40a3c30a5c18851df8ec203b429351dd978e2cf40fb8b56a3b7079c5a651d9888a11ca8ebc9fd12e131be2f685f90a193126108822297f331bc62481fb17f147560338090a3a7074c5934f31832206140ce8f30a3a32c240fb8b14a39f019429351cd83ce2d028e5cb1d1626052458451c98d32130424a4c3d832a15a461e51c789d614328e2c62d0cb9470e3e385faa3830d9434d803b044946fe34c84c50dc146f6109805f072a09148ddc3d5121e27f44a351b98fe6214a8dbc0f30265034631e846510e10336066800f01a1448622e91208fdf222c43747e18fde1f8434851b5839607ba8d7c62f235d46ce2ff85af0c9946c630a87e710ad46be44891ad88b221c28d5c61910a946a627886390eaa21c420a870e8277214c42a87c50d5a1a4209ac135002204ea242c215008a1ac41bd827d0475120e242840b0905026604c800d012d469e0338096915b15742cb48ab801622b445545018146140406551a5900221bc2f787d0a347444c4d551478666451a8d0c46310e5467e355826b0df5467610b83ad04ea09828cdc7710d6e1b8a8ccc69b0445465e22f886c91cb242c08788b5916a23928cac5550271464e3678260a323085c367827104bd463e052830701d922ce4a3894b115222cc4f789c70ffe19a43705175800245d28c6c35b083d462e1aa83bca31324344a45187887210f411e518593fa27024cfc8b3133e16e28c1c0f302e946064e3917f93b6252a8bec6130bf545ee8bc86e093ab27f44ea49ed916a27b26cecd9d0bf545e648689c2a2ef26a44b6490d93fe2412473c0f5083d22e645c890c85fb268c08888b911cd029e0e780a685ef0bf417b841ea2eb1a643709173a292125a8b8c9db133d45be30684eb0a8a14328b6c2630da61b54439516b8daa09828b4c21704c5459e079816ea217184488551658876077a08ec12d023a00a28b1c119024e00a20efc61703bd458631d81cb01d607c28afc6390ec221c28aec96911a727cc469515b88661202883c5db220d454e0e4915291c7276c47149cf93e6273a8acc9ff12cd455e38b9155892a273c4f98968932b280448e49939366265245dc8bb1325250e4ca89b31285280e0e48a02a2a710c40f05151866e11f28a7c96d1352242a8a6c6190a25452e4b389ff1335443630d910c94071874501514992ce27fc4e14a03887e07824f0c33722891e364f0878c93c70a5c18949e1940628144f048bd917a278a8a3c42f08f545161fb847aa21f0fb4887514388320c6a8a0c0c103c144fe10c821b083d44f614b82dca25744ac5e9513b887a1cd442b51238886448a47aca0111e944e607d81eea26f257449aca01126944d624384890bf544ce51d8a39005144c62a9856ea25f154c2c7512d86aa0a5c21a841ea2570c945bc5129886e04848845127962e0804599512583c2077421b8136a2470d4c1d051218396056c0f7511f920644764fe890e92c3283c23988c1918225824dbc8a9136e19c288cd11910c5446e040815f037d4466505892993ca24a2492ca051249445e0798028a22b072c0f85113940a280a888c3eb221f10b423d510d83920314885c43b03c122fe45f88f883bf072409181dea21307240ef5107811a0702882c4f10a49) (ReplayFast.packedGroup 6 0x4004362858d073249f43e192b0a59f1a9c38287910e6d4ace33384a2a5174a2c0a5528587324a128c9c395258530960d98c24a3071be40484c3580c64acc9614c25808602424fbd26d01b526860cd85b892db0f042c0c187184d098e1318e831ff63fa42c08287107620944188ff9200640042c387c312da3dec9608fb700c64ab44b989ff13d21a84967496d8d8a018493e8979135227dc3ff838f073a3edc10b91928b033fa47ed918312da1be437484d91ff226847db81a1261a1604611c043011d16067fc8fdb1e8a15a46119003102e40041c48369184a15f62be85e90b01308e3648587072e16e24d0cfdb0342085c98545b98ad200f42dc899b134227fc4d4896713ee125c33487fe92db3fa48c1930d1fb625b47fc8c351f6e4c4404a80431e8a066c611881725be400a988cfdb261a25b47fc82852542400c40e81a11f923f6c802846d090630aa987c8050d214a8603192a0986b3fe47f4821704ee1b3c13080950772010c8018f450b0e15a40cd8c35186e15542bc85e70b2925b6411882f200640043e1896d012a09dc7db806300fe4ace959891892db00ac0218f450d420da42b6849712da1f6a986cfdb02f606b40d28ff91e8a4c347db92df2006207440b90050cc640041c4864906d22e9a96fc6c900c6161c1cb92df25594c360d68ff902f6085c13b86cf261709841c783b920061b142c3849f25bf25e44b889a913fa27dc4cc87ff25b61f0c986527f8d920e5496f51839fd23dec93f84d91ff216247ed818f00c24c2c7db86c9094a25c44fe899923054c36800882920094c2e93f8fe91ef613647fc85890dd21be410b8261260a2da2984c959134549fe7f48f7b00c23f6c93f817b031e06047fc8f451046010c801809504ee4b847db527f9ef63f6c7f493091f6e0e549858c270782208c408927f1ff14c2e7ed83950d9201846878ff90b124b7e96f84a4a6133dec7f4821704ee1b3c1309309012a010c611882f1ff24c1493f4c239e8a3f6c800838906d2308a984c6cf04ee085c1308f7b1fd2343c7fc8589260a2f3a983c81d09054c16408859a9a1f3f6c411882f0b9a06cc801900107123d142c683691a1d4bfe97f8974a60700e4078856903a60442980c05d0b12079c252928112ea002497fc9f311ba035a97ec4a325f7036c97cd26b12e94bde30b81dca5eb17d42f88594a42b259c4ff806324294bce122832d23db47b448752f1881e0c42474c9fd11d14bbe1ca8246a56325e495887fe86ef0ddc1b8841ea5434ab4950807ea56b4ad403d52ed906a208c41790052006400442d87c30ff901fe109807ea5d700cc03d52e992ce15a44ff899b0b794b9e37f871683df07bc91d52e585fe4642971c6810d0600a2970c39d24fa4b7e96192a1a54225e295cc6c10945098e95c8262a5bb067c96dc6490b750b0e17c82c3014a0a8295cd2b91fd14b6602b84a2a5af200434852d580ae4ab2963c38f07ad4af63339216a573199c9645285831a1b1494249b993fe26e433852b1935227da4f6c21704c125b64f6896ca55f4b2c348528580ae1624252897112ee27f44ed88c311da4a1290ac9732411467600f80cea30716e42dd8567200220a432490048d8f084c02a807f8d8e485203ec7050e6d000603e800100fd0ebe1d7826084c73fa413192bd1f6d3b5e0d3918284c73fa476b8ffb042e1b3c1318fdb1076467413a88251ff23dec13090030b3606342c692b084c71b3c10b8fe900ae1a9c9638ff9034601f446688cb12b226a44bd8931255a400c40e8817200a4abc130826304e21bd437c82e11f9211b4193832d05461dcc7ff87050e6e1864429843325714b1e7f4803310464b1a957d2ad255e400a969c46b07ad4b463649216a59f159c3ea52cd853e107a965c4f10e1d47de8fb8966a51b075c09c4ffd80664a4276bcffd1ff63fa476b928ca59300cc90b52c7a0064b163629216a587084c3648246a5831b3c8ce4ed780ae00cc03c88cb135224c4466895913f225ec46289ff13d24af47db86cf1046400c362927d1ef646747ed92c1071e20d4417900520021f0c3fe87d50fae216c2b0835f06d23ffc7a292ab01e606a47e4813708da1dfc0238ed7065d4b0695e8fb70d9e015c0198079119a25644bd8823200649f47bd919d1fb6085c130826304e20b847e48057006601e446589a912624b0441a9004a5831dfc95fc46d06594af602b8033257947fe109818b072a47fc03e52bda56a01e295bc2e504894abe1dc92af1ef54a367fe8fe91ff24a347db8057033e4ada95dc9792542091295cd0051ff2198c324846f1a414ade03e92b5919a4ace4ac897b24114a367fc8fe9042e1b3c9468275233a09847bd83af0b1206342cd92b187d23052946c6cf042e3fe47f4805700e63f6c0d1807d119a25644bd92ad20064ac47bd83b904c209c49468fc8a5633fa47fc92af8b12128276bc2b11dad46de02391b6a55b1b142c384a4a51b1b3c10b83b904c24a3440e86f5200a1dfc5e952ab86024642954c1b7254f0a0c04c52a588ca18f48da42cd8f861ffa160c2cd0582107a951d15912e516762ce8918a54326a448b529792f24a5c36d529f8be2142a454c8a912c94a763428762a5371a54370529980de3edc7f486c900ce3a0c25d804f033e486294ad2950dc14a5e4d489c8a52b475c4e0529385ce0912948c6a10ace)) (q (ReplayFast.packedGroup 6 0x2c2a0f4c0051fd21aec996934d09524c840318fb71ef63a0c1398fdb0dc2271c4ed894b22ea15841378fc901164d24033846b03d23d14079813702ea0d7c1c783d083d33fa499080631f6e3a0c1378fc904e63f6c23580050d764d4c7fc932d269a12a47bd86e1138e276c4a59175252a4d2410b805d1e1e019c2b689670326400480183d70ff20e3c0b9863b01d607a48b6931d18614d4e9a680050db24d3e2d084daa69b4d342c18fe9000a4cb425792958d764a5424f534da6923a0c7bd806724e24d349a78ff8a6a300440b8534f9ef63fa499080631f6e4d24741806724e20eb47ed8e831ef63fa49a48067000a30947a28193095e2c5a9a6cf7b1fd24c840318fb70772400c1d68fdb2692001425c8587034230da9a5c15300514d2674180051fd23dec0d28f45035a4ca47fc532784de024a8d3c8d912c923be262932685bf06ac14191a6848f1af410991ef048d0546034821704de0bfc12f409783ce11ac0a883d7012e23ba16dc2db081e0b7a9a3c5eb0a554d1607f81bc9ef73dec99080611fd14d0e948914b0b794c56141808ea4cb131498a49cb84261af41ca89cb24c94d0616a841ea30311b43c283d723021b9299fc09d01b54cf601e9314a677007c06351858bce44b62f58526921f1aec487918524a9255622d912c91f323e420489b312a94ce636c84daa66f079c06c426184e601a410b91fb0da60c241868260a66b0d7c09b533380d209cc1d7497183ce2ff248cc9591231243e109890f12e2091c998c4a5071e160c0ba532f83ce027406c426184c20e9420f48dd93e6237406c532d8d3200128f8c21323360b9c8f8532b83a602d28f9c21305ce1dc48f9532989721aec993c03d237e452498a5321800a3fa42579320a483490436e53258d3248fa8f7d1ef0dc14c869908fe8a6470b040bb516b842e0ee48b55321800a4c7e34c86bb247d22ce35d83990b1a22cc1eb524b842e492c0f5531d9056120a4b3c03d000a1a6435d86e1138627fc4b384970ada2064800531b8bea167a986c21704a6092c98653198c7613ac2925317842e098412f83a505ed279630d89e4875f085c1d74e839d0600142649308931728044c553158d324a1a989c979135227248df51c3a38617ec07d855ea62318e42fd530da476492c0f7530b8426091a977c2130d7a4bba161c70905854c267f4930912f226a44e4930aa6133a0c02b9308a617001434c9254a577084c95c82ef257548c60378217077248c2984c00526031aec25152f392b2233400049cb923225644e591bea5db00bc0cc807aa5bf038c01452db8b121292949c21325254ade35e88f0a563028c2fd52358d2e49521d7c6d5075d46864e488cb9352232c03c5005a29249527ffc8cd246a1b7a7fdc7612341343e3bd86de829f03c40c1814e93df06c468749eba3fa01d24f4c9190ce225644df45718ae217ea4e6c2850f661bea4a6c1a501210f4e23683d6812f26a44a640059ff63fa404b804f139a3a0c03380691ef63edc36480051fb620ec41288311ff2400c8008589073a27a2002cfe9000a0f4c04b89cd1d0601a47db80671ef60e547f486c9009e3fec411882f200640042c689e98f861ffc95889f4939b4b6c7f449bb832e0da495b452d93fe273204bcfe9000a3fec04b883b07a5025e7f48005012e0f4e2568ff8812f3f6c7f4800509523fec411882f2006400436287c325b63a0c04b8fc9050a49cc7a2836907a6279c4fe89ef0a5a1b3c3658fb71ffe0e5c976452d905e40041b48fe91046400c362852d1f6e018c1cb82131046400c41790010f861a841e989eb13ce276c4fe89bb122a27bc338824925da1ff437e82e11ffe21643ce87628a5b4b9495585298a5217c429640979ff620bc8008835200a208c801846d13d23edc367809693d311b43e186c500c60e5c03f89111232243c4ff895913fa27a44fc89470ffe0f441eb858d06be0da40bd8f7b1e8a03cc02186a1026e15843ea40979ff6208c801882f20021f0c00284a9042e09dc1309273071e3d141b4809707a71a842b687da812f3fec4179001000a12a413b92731e8a0da44f489ff12920f4c0bd8096a5bb07940b852db8962001295bc397237601fa958c9db12ee129a46cc9fd11b127664f989d8a5330ac434e84fd25cd4a168f6832a983f1b24031821305ce307a93fc21325e549ce0d98d0f8086025260fc6ff048a277e39f891912b2277a4b6c62f0cc1253e0f380dc84c728144a78408800b098c0278ffb1fd200144b6806700d23dec7db86c9107620944188ff9200640042c492ad0f860e7495849a383124c02476cc0511da307a4b6cffb04c600147f48e83107620dc4128ff9200a400c96a858712e227f44cc92dc91e3084c95b48ed88c207aa002cfe9009e3f6c002806700d201947bd8fb71e1e0e5436488f112da3fe40c788ec92db3edc7ed8f7b072a1364411896c91e301a47db86c91fb6019c7bd839500ca3c3c027817b0106343c7fc88ed8b1212944bb89db11da079c0a840059fb63fa40278e8325be3fe40028fb711e23dec94c8ff891e3162493f40059fb63a0c7f492df009e01bc0368f7b1e1e3fa47fc85891d06068c9429003103a40144d1800524e6192447893090b75268e2c481a300ee23344ac89a325b54b7e7ed804f25be01bc7db8033033a4ad296fcfdb009e3dec411882f2006) (q (ReplayFast.packedGroup 6 0x9dc37d536fa25a4dba372c9c10dc71b9433386e2a6eb18c40f653739daa074c7a1532f9db24cbc7be536f97a24dbc9b8d36316994dbe0f386471ef94db63238feaa6d70ff404944ef89de029a9b4cdd50bf54d9e7bf84b51ef14d960f38f7ea6c718ec0f6536187822d4c5a48b590ff23f949aa8fc0a6bf3ddc1ce8fe4a6bb079c7b9535b83ce3dda9aac395072e3e129a8c4fb092945ce95984948997132c9aa45dd80ce343a265c5dd0996010c02091728bbb019c9a884cb00860044002926f035a05c40ba845d222a17bc2f386310bba20bc2bf535989563c329abc6c924d94d469a8935580ce132c9a9c0111a1d469e8d380d8a6a3001426580412266010c8b9c1ad179e461497b912d03ba15e45e88b33179a168c76c81d31e8d452627d8ed09fc745249a3457ba68e1a6401e9172899715ec033800509964d4404a83c302f606ac0d2912d1fba3f647a08647096634dc2c38fe51f923ecc801897722e2205c2de856b1fc54d46265857b000a0a1413b82871f663c2c7e28fd900b612ac95d44cb80ce132c0d68090a69b167480152b780b64ada9a4c6bd04894d1e34c86dea67b3f7c25a8fd8a6433f1c25a8fcc899715ec03393470996024a972c6bb0f0e47ae251859da3d614fa265d12d000a132c033933d1a1e03cc002932125ca09cc7ee859d1e814c860028feb0b3a3d0a972c00509964c84972859d8c8e06542ce533d83564cf29a3c57b00ce024c896800509960a0c99ecfdd0c8e2f42936c05b05ca091493680dc8eeb1e1c3ba9014848349b4120532d89f64722990c9f71e223f2c95d8fb8a5334a64801531d80ba48d635d878724694c5e3c3878120254c560798d0ea6071bc4411882f0fa21a4297bc5ef0bea149a972c9f71e7e3c0c95d8f3ca5c303cc923817508ba4b563189114a587192c41a8ff68997132c7f584b5200d15ee033857b01254b0602e92bba0061b2495cc2e5253325ec48c8244a52b47143169346a50314a493dc30124e31b4c12f526f897e12ac7f5524b9e7a074c768457b80ce15ec04852358946475c4e086e2a413228424151fba26600128f9c62d24ad470e1c78172a33f18ec2329114a26713042558fec821f043c741c8e30015343e0b8817508ba30e631d91148b3b1684002912d099630e22bdc3c700ce00140d681a50b3a3a0c2bd8f111f9611ac8998277200e14a47f58787096a017435d8bd309462ef48eb848313821e4c6879008a2673f2c7dc82e500b63fac3648245122e25e425584a28af70014323919f000a191c1e3912d1492292c5f38bd10052169425984f317c23f1c293846b0bde179c5e2857b1052120a741c59d035a019c002828504de3a0c78890071f72016c35e91c326160e3c0bc863b1fd6149c25a84f32265470e35e805b122e25e47f584b509453a0e0028647233d16760d683c700ce0014013802501f203ec0aa859d1d063f2c23591c304ee401c2948feb0f0e1b4c25a8bd30ea645a28e1cfcb1e2200141458fb905ca016c2948feb0d961b2493f87890f02404480486a70e0a1a44414881d0fa1467e8968bd10997132c2598fec9d070014323912d097e2f422cec15301de06940d68005050a09bc2ce8f471e92191c260919e8b3b001474190071f723c44109805b0d7a130401e8b4d1fd6400c2ce8973048a03544554e83800a191c74184b3233f44b45e84e839d063fb2896d1c50c5a44b204bc059012d466689a91c2a32709b498b518f80c24a028c3c05b24dd45b60359270a28312f493d51238d7a47ca687c6951a1d28160e5924a94031b0495d49ff832a4c0a4fec21722d927ee036932693eb010498a49f3897248d24edc051256d26ee02a89ba937f1dac94c49bd80aa23c24d9c06325c126c60319192935308448cc49a78c364502110c21104410896108822483ab07140ea49a58792448a124c213049109061098240848b084c12242438426090a42fc84710bd2196423886490c3211c430485d908e2172431c84710c5258e262933c928b258c4a248fb92c623ea4c7c9b3136125fe4d9898e92b326cc4bf48b792b222da46bc95911ad23364ac88cc89d326a42744979935225e246ac9a911a924de4fd893692a328044a848b1940222c22f2ca050bc924f6502893c930b276c4fa490193b624024bec9f3130923fe4f988fe91a327fc46848a793fa229a338c9bf0ce1254e4de86708bcb26942f24951934e1792274c97d09d110264a9840891632544204400b9162002a457c8af0015229e453800a916f22dc005517583924bda8b5c05d25710e360db838ca28f018c961513b89764b52885c21723f5088e34f82228b2312242c8500380c64822800c455228d3fee10a91869ff31b3c8cf4fe980da463a7edc1c9221503f60e680fc85430864150425f842e097a12ec21704b9076e0e481da83bb07240ee41e38392078a11ec215047908ee10a823a846f085411b4239842a08e212dc21704b50d7610d835c8abf12242af4235842a08d20f6c1cb03d907ce0e581f283d7072c0f54fc980de45aa7dbc6391ff53dee03792c0858708641614f4580da4b92787c61922753a0e7da86bd11dd27de02e80631e0d259e10989f7048907a6014868104bd0016002934d03d21b642e484da92974d4404741e983d24d247f4932100c63edc7418f7b00ce023c008804302ea3d141d68fdb0326) (ReplayFast.packedGroup 6 0x491c07788b71e8d4d3e9a78240a77745c44bb539fa55a161c9cf53b980ce4e2c76d809d01b207940b8924701de3d2445bc035116d4ece307884ea75b2c7c9ba8b08a74b191c002539d97d214dc5ec5393834244b460b532580b644748eb92ef20063de247ec0050c8e16848968b6a8b0b44945a54563874e05d227bc05f25dd082e323818911fa26044cc820d041614ec2de85bb084a18240ea84f70ac61614992539186fa15da96ec647032a4b7294dc09d186e00e494d8964a6a74d4c047524f800a079c3238987a6c6493c5aa48d78a7602d446b898685fb0bf42de538b8082023a992c5e511e54ba622a847ea5bb4ba44b1529b91b2229c06c80ef25b9091e12086f90482091c94d84a91e263eec7e692c11fd94a6e1238241000a12a494d8f071e123c3498ec78726ae1b8a94dd29b1f624c747da529b8d7a1b947e3900323ae270437186e125361e0c34b8fcf1fae3f4e4248fd28ef31b8c4e2897d0c8e14fa372d2b70f0e44743724247848212a41418779048e3eec7ef93991fd9091e3bc8283048212a49928f071e16017c12353258ef20904992938b0d763ed29c7c4a30ede4a5a9c5c69900b212a437089c123ae128c7da5361859e0332992d32505061a6435e84a90dc227048eb90031fb14c9602c84a9048f0e541234779848212a43bc8f071e261af478689f726494d6690a8c36a6af27045fed1d720051de612084a90ef23dfc7b986bd25063de23bcc28304820214046808b09522ff43bc8ddb1fda3eec7ef805d200628049db8c3512f640541c78397123205d40b99017048a007c07c80fb0da24d623bcc7791f6a017498f4779800a4edc9ab8fd920061a6461a897323ae0e3c8ac89c102ea4d1c00f80f30ef23d047f0803d059e4e2a9abc05b26ae05d41c7936126154d5e02d801f039a03e407d93612616091403f838f26ae05ca9c5c49509ea032a9c4c63d22294d5e17793572507400c8eb9282a6af0b847fa8ff10da24d5a9b0d11d25072704941535985c24d5e8c2863b24ae17ec065870b067e0b042328762a65b1a543bc86dea027124c24b84f509f21a4c80982cf0f2e01f2613c4f509f2032c167900897fb0904042808d0952001461391fb17fa4e247da4bfd84262ff28fdced51da244ce80186991da7475c63fc9c124a92ff604e805b276e00e45fe4c279fda3eec76d8c0f80b602748018c3512ea0e3c935817303ca0362123c699048d2ff661b8965223a229c98580ef071e05d2476c8ed1e8e06847a048ed832606547ee4241a3f623b48998bfd2266090404c44cb9fbe4e3c7694241800a132c899824111da303c139826f18fe309a667c6970dc131fe002805918fe4d5c0c392351fbd31fe7e281e7199d309e7e38c271fb130de01c932c984f079c0c3846b180a4df46154c0f80d2303c04a80412715303e7bc805d04de4e92476c4cb11da31fc12091331e0a303c613818910763c42613cf0d186e16344128f16981f3c347838f051e160e540c38c27186e0f042c488231e2123b69b091330996090463f935911da303c9ce53718d42125a9b0cc7f26b2132c7bc91330482303c476c28711da4e749b082871f664d74667c187199d4d8602e92bb27323f12476c2871f6a3f1c7ec82e51baa3de40f3818711d94d668998c7f050a026263fcc7f23f7132c120913323f63c129abc1e7199f4d8c6024c7f848244cc265800527263de47bf8f73200625d44be9371162e07ec0fe8bbd17a214fc45187831f0d303e667939b181e337c0a18c7e999f303c66f8145199d4b0e34c9122a4db2f3c0a28baea3f72c5c5e7814502864eca120c24126b20012120d133048247ec5fec2770131025e0c383990b1a025a120d26d24de20ec0029361048249b49379133099600149ab84ab2586061c0f38bfd26ea305a9abd39100090906002824109563ed2120d26d050a0a1c26582411fb23f149ad935684830014265926d050a4e441ca805903ce090417284ab1f8d090612080dca6cf061c0f39321a6c62c22936d26d26414cf632588391fed4c868998098a4db00149d684cb26ce4cf4141932124da4ede35e86c91fd94eb67da84b51f754cf6002933d09964d9c8998395275a4cf29dacb1302862ed29d6d367030e079c589939b161149b60f3926c92cf0b944b3536f88c207aa937d26f000944ce9b7913309964eb29d9cb4d27362eba9d8c1eb08ba118412d53af8ea6097a9d6c1b3230a4d8c5a693ab0bb22f429d5c1f903fe2ccc5de93a9886244229bec45703d54dbe9b78f0d09963c14788858922664df29d3c81d201d4e7602e939d1ee54e967bf92351ee94e8e2c6900ea7433df42c38f84a73f25dc8b885baa6df44cc265936f00094e7695d8f74a73711740f55399872a30d29cbc35701f94d862558fd8a267001493791330a524614365936104ee01a412f882f0ea61bec3538835109d4d8600284cb24de06dc002913326c64e449ac81e7272e208c9b053978a5218e43a7925716ae14d45a7539584ee01a4049539383ce4dc29c8c4ab1ef14a8e01c86bb265a4a8c252538f80724cb435d88a8a71b09bc034927aa7173b3c7bf8f7927131aec02e803911524cb29c3c0591daa3d0c7da8039013a03c44ff82131d054e162c4858b1fe94e0e29d938192fa25a29bfc395175d4df60028647225a34da9bdc6470b754de61f483c0a6ef)))) (q (q (ReplayFast.packedGroup 6 0x65407749e5848212a412392c1048212a412380b522663f3246dc03d092e15b47e948b785ca016c04e803909f6036c46d9159092a199c4b34247848e3ed2124c00526da0924970924722c23082124cfeb000a4db47a1912d116e30f2123c241048e02d417d89f709b227947e382e51fd600149b682491ef206240f389f5106e198a4facc0b26de3082124c241016a0bec4fb84d91f8e0b94002936d00ce13647f584a9049206544fa4249849227d698a8f428493016c12449e59fd600149b693931fb123f622b8c38849315a401e85bd133626648ac88d9223a125c06e866703ca470c12444cb9f9a4b7479f42fd800a3de49b684ca85f7001405a8241048e0bf447e82fb13ca06dc0d58fb9249e3dca17dc4d91f72191c17d49e59f623ecc2358fbb0f0e2d849048b6c91fb0bf402e80b50482091c25492bb0bb623f47e542fd816a090425480051f6a0bf426c89e485fb0904044817b016a091c25480050426016c4fa81ab03624db47f58f791e864e1c0788569007a0bf41b885bd03a213d44cd80c9013622aa4fbc0b5048212a44f2800493eb00147e3936d1fb211ac5b0912516d527967e386e51fd9235e30d93a8916f461497b85788b7744b45f344cb83ce261a1d5c64b0a7d0d369c0853c81ab4d8c60440b5848e035405a8f071e1a27dc36482411e1a136478884a9000a0d34782858906064eec252434d800a090426c8f110c8e3c342548067069a4e2c763803909f6132c0d081951e163c0c76b83ab248e4b841d891151e2e179c2f885870a1a34ea265c0671b1a0dc42b085691e06010c97080f3026629945338c3b13ca00a21b8c5bd2296124a1a6c17b034a03bc78140b58482035405a8fb500ba001426c8fb909520d347b9858909424eec181434d848202d406a8fb509b23ee4002864705f6091c254806727163b448a4809d00724c5492588d685f70174254817b01de3cf40d28f7326ba16249b18b5281df00f42b485bd133626648ac91d72566125a05ac0d5048e02d412084a9000a400c4ba897d24d625cc468915900b6136417d80ef069a005c00680671efa4cbc0f38c2701b214ec001864b099640421a6d38b011e3b6402183711e8d0c0e32381890b7503be00282410952400c4ba897d12ee45c417d93a50a7613d427c80ef04820c0c0bb82cf04163e02181c4a9000a0c0c0c4834c85f712a4801897512fa23fc935897311a245644bd805b0426136404482fb116e3df499781e701b2026c0018c27099614ec3259010916f05ec45b81a51fba3d1c01e83711db2132c808864b08de14ec10784f509f207449b0900889971ecc23a84f9184e402404d82cf01b60b841a44475892a1a84414900c86e300f404e84fb26550bee801897722e205ec17d81a506e216249bd43718c8e16f42dd85672742205c7c1434d8952001418185890b76461437991c727390c0e767864709f614ea17dc6470b7a16ec2b385690b0e3d2c40b8f4c841706242c48b1c81df019c9a940b58482035426c82470952001405a8feb26da03bc17d938a81df02a46eb8dd300b605ec07780ff036206947ec8f79072a079c10588d911d24a2a077cf43007a15a42de899b22b24a4424b84931fe61a7427a8fef0f520b3c1a780cd0862213488440b58482035426c82470952001476a84fb013a3fac9b680b501de010c04782fb80ce3de40c481e7275903be76a84fb0072016c07740b59daa00e47a193730ad202d48ae849281df3b5404e88d70a764dcc4c081a511b24cdc7bc40d5848e0904002934f01aa3c1c7898f111e1a4edc4fb84a90bb61a6490a8c371d8e49544e0911d23ae12949c580671e0a4bbc2c68f0b104e3c5a06ac247048212a400284db01aa37347dd8fb500ba1aec34c84a312e625d48eb915924d6270461b932d0db63b447de87650ede1e0c1678349069e3efc7e182e105f60c0c23b80dd083e07949ae80f900ce06b40b840d58952469c26584a9276e400c4b9897b12ea49ac8eb89c101aa06dc4be915900b603bc6ed8f7f26ca037406c82e105de000c04e90151db601044fa901326421e8400c856102fa40647a4864b026e14ec29f837109ea1d949918475069903be0db84a92006475c4e0897524d625cc8ac805b276e4cb40778c0f01ba036417080030d32472436d84f50eca1e0c0bb834d059e11e480e4c0f8952400c8eb89c1265a06dc4ba897d181e079c0fe8f810a760b3c27a8176981f175c41c8b1f03ce192c7c340efa006475c4e0897322b24edc61b80ee81ab06dc48c805b0426019c9c593b901aa036404e80ef8d321b6c3c188391db903568ac805b042607940b88173248e03bc1c7824901aa22ac61b803d1d95132e607900312ee498c4ba926b00b6132c7ef8f7f26ca061c1ca928a8997400c8eb89c112ea49ac02d93b7265a4c94265935b1fc21a6406e82cf0db60b843b28348981f400c4ba926b12f6016c1098067035a4e2c9dc8c0f23f5469e02d93b709523fb49928fd9036e4a6c8d347a188f21e841a6533d8bae2f9a8d3cf7903ce1a648d38ed5267a4ef44e089c511b225f406e853f05c21d943c1834d08f23fda9ded32d0db63fbc3b28783059e3fdc23c834ea34f02748d38c36a5373fb402d821300ce4e2c94d8ed4a64b1a6437089c3138245649928c3700ce06b49c591fa916f019c0d589f51db2027406c81e502e2) (ReplayFast.packedGroup 6 0x4bea04bc29f0d21000e05a8003266609cc07780d500ba01a412084a9012e13643678f7b201e097c7be82e105f9025e05a8003266609cc07780d500ba001403482410952025c06e82d5041e1b4c88589ed05c20eb418192e5202e0bf47bf430380ba3f547ba82fd8ef24be493e42d5816a000c1398302841f017410783b90eea1aec8f5420f9f9a3f4435d86990ede4a5c8b540dd8482000c06a805d000a02d4254864b01ba20e480c92351fad08362f985f90a4d037613982d4812f017400284a9200e1aec251897512fa025c80887830755025e00286bb00ba128c8eb89c1265a40249408fcb0f0e1b6c34b88492019000e07780d5000a02d403482410952025c06e84d90d9e3f7412f800305aa3f2c2358529041a404433184830f121d4c699420d8d9e097c18489ed08b60b846ec805d103a403c36284a312ea49ac4be87790a7e3df43c083b313ee4022001c097016a0374077824109b23f7406a80050952192c80880031f9611ac325901100d21b3c4f6825f05c2017410b820d12ea49ac3bc80db1efa026c04e8ed90082023c0aa8029112e28da106c05d09461b149d3400380d21b3c12f82e100ba0c74107916b12e625d48ac926b01b6026c001809d1db20104613847481bb025c06a805d000a02d4034824109520bf46ed8fdf01ba0c0c7e6846b07721b4c12f89ed05c2116c184820d1f920ecc80b841f0d8a128c4ba897d0a7e4c5c3c4884b203108367bf9365030e1de4106890111bd0ee680a87750b3a45aa1b8c5db011d0376077900701aa017400282410952192c80c80dd09461b1440f901681bb25d4935805d016a01a429486d304be0b843bc80dd1efe07940d6894a86070b5405a42fd812e035402e8005016a01a412084a90d76128c4b9897523ae456493589c1265a1a6426d86db0f0e1dbc3c182d51f9e3f5c7e886d304be236c1708f3f0ef203740d98f7503ca491a16ac0692501083e7e5927b2015025e07780d500ba001405a8069048212a413b826f0116023416a931f1fbe3f3404b820f267a0bf480b830326ce3dfa181c3b9246245840b942fd88d6017498f86c50b1a128c7bf897512ee49ac497897d22fe14ec27a84fb1db60bf419380db0546026c0654097816a09dc12084a901aa001402e826f01de0b5498f864b012e207c80c42d59f9648d480340978482023405a826f04ee035402e806909524c7c7ef8fcd202e11ac04b86c51efe128c4ba897724d645fc10782d501ba0bf61709169071e0f5c0c993151e910b560f281fd258e05ca077c0b501aa09042d084db01de3dec9998069000a0b5417e86cf04be0b8402e84a90c8e0c0c7c293a1255a25dc8b885b50ace20c47c140ef816a01a412080d5000a0b5417e85a109b61b3c12f82e113da085c2548647060603bc294912d0eb2292c377930e81df03bc1b88f8486071624181877886e30174362939f134606847bb40ef80ba0dc47f281a101de3d340d2931486e30174956939f12ea05ec0d0819524d6253a181c8df22e20c0a17ec5a1000a09dc139808d1fbe191c0d0912d163d0b562d09339048109862c386470b75083e369852881ab090410788ed01aa375400287870d3202d403484a905fa09cc9998ff50d721b6c4e189c122b223644748c371daa010429486d3221609844f682e1071e0eb47bc805903ce035c04d8003001247240a584f509f205f47f78f4305aa075c06742fd9baa1e1c03484a91fb21b8c23589c3138a271c8ac892f22fe30dc196832f1daa0b8417482a300823fc4369825f22d202341c783d707a2061c0c9835f1ef23d0c92183b70766075c20f870d04930284150420f816a132c7f6820f05fa09247ec42fd8d9e01a47bd933313c9092610780b500d2132c00286471fda1b3c13b825f05c216840d082491ef228140f38c0913ea4e1440e86628493132c0d0820f016a3fb4367806904ee097c17085a10491083e05a84cb01aa001412086471fda1b3c034827713da097c22d85a1041e11ac7ec8f7b05f9083e03484a9000a083c7bc8a0503ce1612107c17b1baa06941d98f430ad200f42de8371133a13d427d84f911fe3b547f7820f03a2033416393408b0b16145aa49f79096107a4f2cf79140a079c0c493851811132e00280d50f0e132c120494f9e821de498a8f768ef301644a744cb89521de206ac24101aa132c476cfed09b23faa265c241016a01a4254800511da3f1c137927b27163fc42658ed491db090405a8069011a4a047e340d581aa3f1a265c76f01b330dc27d834c81ab001412080b500d2035493d86470b424a545b540d580d212a413b827304de02347e281a10c8e2c7c26592e126ce3dd205ac0d51e0e001412080b501b23c4478684a91e12136498e8f1285f74d5c9a3424788ae120206cc005048212a406a8f07016a3c2478680d90c8e4d3206cc7870f123c4c78c8837103a3c2c9508f1681ab091c02e800505f602d412084a901aa3ec44f28fbb09b23ee432389f70a7e260c4c0915911b2475c25184a1255a199c7e085891ee6019c7dc805d11da079406c8003092e15a498a8f3c91db3ee40b9924707623cf447680ee93ef00147dc86470f123f0c41b881d1f663f040d08587225a30fa4f2c05d095248d206ac005016a091c17d82410952279426c92c11f96191c4fb8f750b1206240f380d493ef017403393151e7e)) (q (ReplayFast.packedGroup 6 0x41426b84d521f2258c8774105815e026c822938d0a51026e082809b21de052c0048f7102ee43e401e85691096135c86d90b9200625cc8ac849709261a4c35284fb20363c0402282c90471212e082814b16c51e864cf89768db7019c0d5808e82ef1af404d90ef00121de2082c14b00123dc4142828304f243e4848901b0d7a47048bc86da8137052c0578f2f00b6084c0048f710f42135426c90b921b643e401e8699200625cc8ac890d239230dc24b84f51e02010442580cb013622ac46d810502ee09e4112901a91b706dc0d688b5a1224e647d7484b85460b244d4901a8f43052c11f80af1e5e4aa484887a1013206b47d783c103ce0e549b18c928f434aa4848814b00123dc4142827921f2406c35e91c10d3645ea0a5c4a90296026414288b321f1052e3d0901b0d4a12a42dd92a9212200247b8803d06ca089448188e9015e3cbc02d81ad1f5e079c1ca814a8f4300247b8803d095216ec9549091015e3cbc02d8213008a09e41e18faf217203c41ca81e7095e052c87c88eb0d5622ac11c809d05923c022dec4c521f116ee0a890ee8013002485c4581986e43e2004c00921de06cc02185bd208a16ec61280992552019c142909107823ebc87c84af072a16022dec06904de023a2ddc00921de136487c80af1e5e0174254931e8013010c0578f2f00123ebc03381a501e642e402e8091011e12a4142826f04f243e4822901b0d36243a2dcc90d044916762d0813d0b36162482290910782063c1ca8c28801304f42d08043015e3cbc0f3859d21b642e42cd8589001243e414284d7272a026482281b121220f041ca9363192d002685c8589015e3cbc0f3818900b212e435d814f231e25d400488dc8b3b02bc79785858c8e14c40f3813d0b42261a16fd215092d096e31d91b482a312b485c40af815e0a1487c88b3015e09e480d828521f20a0c848826f208a096c0218f712382044e2dd8902815f02bc2c2802b008a010c020901b1ee23c0435281130952136426a90b921f2436c35d859c82270264954817b035a42447d7836503a603c44728224815f43bc2dc8f7102a243e47a29045007a15a42c280450082406c78086a50b7a02640bd80af21220d94112890911c6074c08940af8d4a15a401e821305be3ebc078805f13fe238445a88e3114e242c4b58c49015e12622dec4a9092e485485c458580ca16120a8c15121de1de42dcc0650086161604984a904b701942de825b21f23d1414290450126135c26c90b921de16145fe89650b723dc40d28faf0b3616243d083c707820e5466845b9807a15a4249849709ea1a9493a82c9203516162c290da84b716f412d8f01109643bc0db81ad21223ebc2dc90450782236c9bf45b9909643bc12d826f13f616e426a90da82a31ad435e81512089212e85c85bd0d76212c8eb814f1f5e237e0d287788b7b0194047828504de43e482286bd0b7a1b6a46dc4d521b64d6485c47758aea04da12dc0650082096c3ba8092916712bc85c42ff807e1a6c36f89c322b2243424a8c4909ea0a8c93a425b80ca010472d84a92172212c5fe904504de054417f868104b5212e34c8c7e8f4306c4848477584de411435e827920360a0c848877509524a0c85c477991de3dc23bac04100ca024485c84af17fa4e644818faf238206947b846db84f2406c34d86e08c971e1c838876f21fa4e3482290b9096a44ca2dec9c10b772ff485c45b98a6216122cec0450086010480d8f711e0230dc130896f0ede1e0c3c388b921fa440c83891c1060a424414187a08b0b3c0428784fb16c915ce01f8497044a158499a4515927e0e82287c50f0bd614521dcc5890d8a0e644d042fd8d92018c173929884b7096c10b809f05fa0ee22b8c699200a30da29fc5e70a4914ee18786d322d1132e187927088eb4e842c493a28773096c91d845d03dd0bf6014816501d909867f18c368483063c1eb41818ae615c20a5c0f10302052a0a7c06125b502d63ef86908007000c05a824109520014786826105fa3c1403083b908ea3c442c484cb26663c5c93e897724c614a403486d313da0e3c0a78c231e05132e0018f0d05fa3c1423a8f110b12001412080b504c20ee4785818f182911d60028241016a000c786826105fa0ee4782806100d212a426c8f1308ea3c2c9998f170b1a4a8c9c58ec688eb000c1208005016a3c3417e83b91e0a14a40c384d91e261a6403484a90da64e344f68f09071e11ac8c088b31e32207c78b43b99e0a0184254827704de3c4c91a8f0886071f0c94887ff130a25aa17ec26100063c3405a8069048212a400282fd1f923c5c36283031e22136478986990a521b4c9c6825f13da3c2417083ad0f0e3c2c235928f0db50c0e7e48f170d8a01a425486470b0e0c0c78986cf1ef627b4785838f034230fc2dc92e11e050c0e7e48f170b0e191c362806906061b4c4f683ad1e16068460a43039e2a1dbc2ce849e85fb000c13080b500d20904254800504ee09cc1378f131e163c243c3846b0dc627144e3892f22fe0cb417085290da645a41c783d703264c5478142618482000c13085db1e21098600182611e0a3c3400285a10c8e16242dd42d587c211ea130c0030482023478680b5000a06b47e48f1104c23c5a163c09d0d8a4bf2124c2c7041f1c2412440ef807213ec06ec53d130626048ac91d722e5035602e916b05d2) (q (ReplayFast.packedGroup 6 0x16e44e14585801606cc611458180d2002c022826906e30dc40494573865647d4371456b80ce06ac04a450f850201140348140890b1aac11c4393921a270c36f4307921a270c92a42af93921b8a087c555247100ee298821d20e23c0416d850f055613ec60d400ba1de002483890b90726406c005802b008601047b88f01095a15a41558112801743bc85c84ad21de002c85c839320361a9418390f92036019c01d856b01e600fc7b8928712de22e4112848506ca043c047403b860e43e480d800920e20d7c2b9817b034a06ac7b89091007611ac15782248ae7019c0478277208a00fc1128bfd120515ae0338573122225cc01f856b12de22e41128485011e09dc82280630d924cc48a34485834a06ac2424573a2b215ae01f84970ac215a47b881a5026d121684883651ee10c1e80d86bb09721a6c183848521221b844e19159121a47047b881a501e615ca183c00920e200ac02180411ee23c042b482ab060d12160d5869b0db609cc822806309721aec033890f01e61de21c9d0b9001643bc1c990f90d760114242856b04d241122b5c4b900ce018c9948f71034a03cc34c890e890b019c46f808e87270114005806721de0a04355808f047606947b8856916ce1fb42be4307898a044a168c36523820abe8c483d8854b016c17286bd24fd026e8bf83d88017002c85c403585a208d2005cfaf006a3cbc02c800b1e020104877858901360a948228069272a024c87c82690d7612e480d84a50d363b4a152c059001241c436492b90b1212b4252409b89523ebc2c48f2f00b2026c87c86bb2626129204dcfaf1e5e135c2c290da806b002c78080411f5e43bc03280350126023c254817b0136411402f90b90b121b24252897b123226c484881b11ee203c48c781e5247609061708244813742e40328035099643f40058f010082024c254809f1f5e43bc0048e5b00c2162436084a512e625e48ac89c9013643e40a086cf2036097c352803f092a0c1c27a80cb244610ec16c409ba1fa00248388771268d00d67d790ef006a406c04d84a90482411413b90f90d3642e403085890d763b4c2524241811a12a485c805f047e00d480d800920e21b242ce8bfd050e270487c869b22461b7c87e864b02a3147c86d409ba1de3ebc0058f010136424414390f92172166c25c814d8b122f3a082c5890966129204dc0411f5e00d480d809b128e45fc88e89c7029a041487c8277208a451c85c4105878e406c032800920e2396c36c869b05164c3429d810521f90536032800920e20e3c1ca9045272a14ec87c90fd0d3604163b886b70db9026e04d838f020a0e5487c8277208904161e3901b00ca002483886d9051614ec87e87710d6e054417f409b80120534838403584fa09a41409091208a272c87c400b9f5e43bc004907100163cbc01a8105013609f413482812122411487c805f25de0e5448a917f029b11ac120409b8152002404d907082271a94624914f092d041603280a9001241c404980450137406c16d82ab02a22de201ad0b921de3ebc01a85890b362da201ad0ef011a12a47d7800920e200d4822809b212209f4143901b21f200dc15581131351026e1e3818f072a0f045894035815200241579070801702a47d790ef001241c404e809b095204140f2800b029a00d404682a5208a0abe13982692122406c16d818f05562c32152c00920e2461c105c6c9217100d60218035011d053602c800920e201a485c90450b121b2417292ff094900d6069800920e2020c0d893b103d64244235904508c2115c909400b83ca02747d78f7101e2060c01a800b011a082a005c059142e002c93182a50299082e7b8800920e2034c0548083276207ac0e990450816118417281db1655041604d8faf020a02348e641418d9e1aac4f6825f0476255411c41059f5e43bc85c859b0415026e06980a921de026c082859b01323ebc0bb8141163a0a962c490b88283063c2d6909116a60f9c0a093b482ef2f3c58b81431699041604c8faf21de166c0828b17031e49b41f39090820b0024838810503d5043e1439090820b102c20a846108ae0b7408285ad16fe2f0c18f8b92820b2c3c58a80af863e2c3204dc00920e2034c0548faf21de026c7b880430362424423581e7021e2d345a5848310ea02bc217847b082a0b72057c00920e23ebc0f3846b1696041480d80d31cb2397405782af054a05dc8878235050216f20bbc44108aa114c22c8b4516922d641748393022348a442f410f83d607b49ba84570c6e2ef45e285a91785041606980a9043a0aac16d80af96ee4df45a1409b82f60024838809d1f5e01640788035268a074c04d901b04220aac05988d3115d026e7d780f121de121487f856b2172166c0888589148a3a0a004c1050b7602bc79781050952026c822826f00d2024c0208f01013a011480d8211013205ec01580091ee24aa40d690911f5e0d940e9805901e2043a082c09b208a4e3487e8069015e3cbc85c805d22d625cc4ba915924d60414780809d02ee436c06d82e1232216020bbc09b208a09bc03480af1e5e05dc87784d5013206b49d891db1f5d05de04d904504de00247b881051e0200d40578f2f271a43f485c916b12e645642b49265092e43e434986cf09ae052e3da86fa820b02bc797809b208a4e3487e90b922d625cc8ac826f00d200247b880410126) (ReplayFast.packedGroup 6 0x132401982af855e01e211ac6f521f1002e3b28f2f006a41c44a3800b21f21e6c3cc90db046a440a1b7c2ab16b508d611a909100123b1402890b900123b1425b88e906de01e211ac0091d8a0144236823500de42e47d784b7031600041b7c8c712fa0eaa11ac0091d8a251c3698e5b04be0b84196893124ee238c015803111d9002e4a386d3001608d49d742afa4ee0aba11ac0091d8a014403790b91f5e12f435d818b2431002e0048ec50eca251c36980511cb6424411a825d13da0c3418490b9003200341ba901b0016107c1b7835d0cee08ea11ad0910eca251c3a98234868f24bc195400b80123b1402883752036002c1a38f0086eb1aec25e8374846b0e941d489470da60024762805104be005c00690b9097a1aec11a901b06eb00c434d89c4846b396c11a83471e02002c4ba43478d76002476284bd116508d611a823906ea19d4180c2a1083d017e38682a0806b251c79789f721f24aac03790b91f5e017c01a88c5118624348eb8301217200247628f2f00a212842c490ef106a134c4179185109d0c064a386d3060209c412e879d00123b147fc86fb20361a4c33a86a900623124112876321fe0a8c31c845f06ce0d1c4ce886e93ef3cbc0048ec513ee00d425e90b8806b0024762805113ca3c0401a901b006201e201ac94706021b4c0048ec51cb60994024825f006a01bc8488faf03164baa4fbc0091d8a3cbc02890b91186475c0048ec5097a4c024fac69b0d6e1dc41c9858093cb00b402880789397015c85c49c7805a1adc3b789c59ffe01e24d1c4f50929267623c9090930f00240c88ec493031dc44bbc07924ee27249a34975858a107a4a7c51d0bf5252e35b938e928f002476290b9096243f485c86c100124b247624901a03601240a048eda0360506135814091d71b0c94948e980123b140158031005e406c7b888e584fe1aac1bc823a91b70d9c46d48e380123b1403c88e1896242e246fc6a50929237600491e91d89236e351822491971a949a848b78d8222ce016921689db13b438748af86aa0efa16fc6a10ada0b7a425d18907a91fb62b481128ef303cc8da46e397fa230a36dc009033a3b122ddc8cb122d0d3603c91fd04890bfe360921685ef1ed41a742c99076082e26390ee82a301bc0a040dd80123b140c5817f21220de47b8405f801212c4762403b80120614762403580160b2411c92590ce619d41b7919305ee005c12e82a10752107a005c3750069002685c803b0082002c1059091036e002435d86c921f2411426c828700d20252004c00b04164244004838d21f10026257800920e21a6402f8069208a019479791ef256d017e01d80410016082c84881b701221a64005800920e212a426a90db00b20bfc1e189c0807700ec105909104e641140049071069a3ebc02f828721f21af413e901b1e0200dc15589a9120644744788f2f048a0b9c87e890d13861a6485c815100b31e1c25a86de8077002c1059091036e00ec86d84d5013100ee00490711e020d347d7803909f6037401d8f2f013a01642dd80692172411425588b68b770d347d78f010016082c84881b7001241c44f780951ee20114078901b04220aac45388cf016d00ee005820b212206dc1a68faf001201944f780951ee201140be803b20350376005800920e212a426c90b921f201843c380dc869b3c04005800920e216ec25484d509b2436c87c84fb186e1e1c1a645bb9e02002c2dd820b212206dc04c45bb84164244004907104fa0a1c139901b21f2411434d86bd0b02240c486911d13864adc79785bb21b61e1c36f84b5217116ee00584d50db642e22cec1ad23a915c602d858487872ff482242ff89820024838878704c23c0402093471382475c005806905fe128a105c571208a082c1e1859c8b0300dc1558c4887871a4c1e186a520350f0e2c090f9001241c42b890450016011414083c304763ebc1af83950b7a245441a85ba8b3b160487c800920e215c4822800b0dc63ebc1ca85bd12222454486917f0ef2406c02282810d5608ec41a835f0b3a440a3bcc58121f2002c01f822506ce20bc87f46e38b0243e400490710ae2411400581ad2172018c3718f2f11e2244448683c3203600f401f8f71044a010c079835f06ce04dc2ba90fe807b00f41b2822487871364022828107851b8e2c090f9001642e426c8571208a1b6e0318067001606b40049071012200ac022804120363c041558c49120644748eb9147071e45b42c184a68b7b017c1ca930a8b03160485c4585813a259a2c0c571208a018c35e8699095e48fa2b8c00b001241c403485bd21f2160425484d52172436c35d87870ae23c04020931f05ff018402e8faf1e5e06b417f808f04d2406a2c0c58104d2406c2c283651ee2002c0348c248b0b16f487c858104d216122c0c5bd21f21604034800b24e63dc436d88b319911b6e1b4836521fe406c022864b8d6208ea2c2c585203516f6034800b001241c472d84d904ee143c3679273203620bc4f68f710d4a00fc87f838f06d6089441a89090b77440c8bf859d88da0f422c0c00b0b0216742dcc82f21f116761af80690d32161480d804504d242e42579255138e45fc047800920e205ec23583d88b0b1a6418390b88b030d7c03483c7001643fc2c0901b07121a8c2c2827721f216746124307807e12bc18382248b3b12a485c9255007e))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac2e2865e92e348a4432494788aa1202487c611275124163fc8860857b0dac15e490186a6098a302c4270c0a02c447fc10d03a923b62e7860b0cbd23a64c98a0c91cb1ac411b48e39e4e079c7d348e184960c4246ec6ab046d22d63089152909718440f04775a3ca129236dc6a50b0119d635580450471148646d836710950f4e0cb803d120a0002186c0f30352011c3ba403b808e04e40e481d90bf5002e03591168013002476280330076251c00590b900123b1428f90db096e0f4c03c403b928e002c85c80091d8a147c86d84b70a42148c1e9830d0076396c46288c322b224348eb900309464114333821700da09c4135827520e2406c8488581006231241128f0105460d9404f8f71008e125427a80cf03b244d42fd80f70051132e3648244881347e42c043d38012272c762430d80123b144e5830d21710f0e07a835c861b0024762803300123b1487c84bd0d762372184c06d0a750b2634d8031118a230c486911d135208949a48427052a0b2216fc03123f20eaa164c6bd00aa4d24985835308920bd44948408843f1b24907403ba17200ec80d8947001600d482286c9043e00249078ec48077251c0048ec5007612a485c84bd096e43e486d86cb0d5608d63cd86fa807700ec85c40dd805e4bb48fb9264807708d40048ec501ba3dc4017803b21f2251c0058035208a20c416f90fe846b002476280dd1ee200bc4a3800b006a411402a9091032e4ad2110c56d26e1037601d90f9128e0024762800b006a411402a804b11ca424406e88c30db64baa06ec947001600d41e1403b8076251c0058035208a002476280550612002476283a921fe1a5c11a403b80123b1401d819d212100ee0048ec500760de40c88f70807705ec01d8faf01ba261c7b840dd81ba00247628947001600d48228055009603cc11d8693121d03760048ec5001601ac7d78185001601ac85c80091d8a037487c84bd0442251c01a90450592002476284bd00aa0de4184cf71005e4ad2164c0091d8a42e406e90f9001a08ec349823580664502110c947001600d445a904481bb251c0058035208a42e40358faf001a1aac11d835f01ba088484889b1072a46ea110c00d0d56002c0358faf04760374005806b10760fd4184403580da132a005c0091d8a087c7978051006601e446191d7001600d4822421f80122384762420b84c6246c15d4101805e131c943407586ca088201ad0032171002e0048ec51e5e0144005823521f2040484888e91ef620c47d790ff006a3dc40bf807520363fe4254883b00ee43bc4629159252101d6351836b00ea24141124035846a43e40809091041200d480d42098096239201ac23521f2040484888e900123b147978051006a242c93b82c900f100d611a90f90202424441890ff0d463dec7d788e900123b146248185046a43e4080909104ea087c005803520e2251c60c8321181a0c3411a90f9020242447bd8faf04ea087c79781eb12e1040610f823521f200247628f2f006a41c40288101203600c447188c5118e456448688ff11b643fc1e98faf031625d41af83650d4a3dc4105820902690f4e0048ec5033a040480d8f2f128e1b4c01a9071046a43e44ba83651ee203cc03780091d8a00c402888e3118a243446d90ff119245fc10f882922060f4c1c7916922ce05d418681518c6e4452080c0091d8a00d4838821f046a43e40058f2f128e1b4c0288e5b04d600cc47188c5119223448bf867500de05444f6804900960e3c7808f71013a065c60c8a5b07ae0f544558325020202ca33ac23521f209ac0048ec5043e3ebc0c58b0a861342e47d790ef0b36162460a421f82f608d487c800b00123b147978051128e00cc10f90ff0d420c248488675203601d44629159121a08941b58f71036a43bc26392908ceb09d436986ab07d20fd44f6800d04750c260048ec50066238c4629159121a236c80d8ff909524a442ed90ee843f087c0bd823521f2002c797803520e220c484888ed04d6406c4ba80091d8a00cc7978051006a41c40bd800b046a43e433a8077118a456410f890d11da09ac80d86a5092a13d441890910b023c0462482a3118e23fc7d783651ee20c240238017019e08260e881e708d60822476c009128e20c436986a90df6176c0df45b984d608ea184c23521f2396c18486a512010c261af80091d8a00cc797805102f608d487c867500ee231c47f88c5121a456472d8497092a158427a85b921de4a1c7b880470282406c62482a30612467409c45b9846a16e233ac0091d8a131c41790ee8417002476280330ac215d41058496861300d4838823521f2087c7d7817b00163cbc4a386d303a228140f3820908d60c9484882751905087e0bd823521f200247628f2f006a41c44a386d300a2396c0378f7b212223b44f6916904d60b841868309203600c403a88c5118e4564486892f11b643fc4ba835f06ca3dc40d480f321de11ac193821f05563c0426384970ac219d420f87c98f920d724bac0091d8a00c40288075118a243446d90ff119245fc4149103126311b41ec48ed871e0024762803520e208d487c817b1e5e01440198075119245fc7bd90910e1b05ec9694675808e4a32250c06f075a27b21d4c04b0d620e0411d4235a1721aec0048ec5097a4b22005c0091d8a3cbc028800b075208d21d5c69b0b010ea63b280091d8a) (ReplayFast.packedGroup 6 0x1b240319166a267104420e82dd072637cc6c085f90bda144c71580390d92018c8998ddd05561a945558c4909f6240c71c911d22cf23c428f8d9aa26737cc71586c9007219e411c91331c9a0a046b0915d8962485a899cdf31c56018c36484af226625e4251513380c61b240e781cb122e4adc1228d9b05c203b21c9c1cd039e085c01486790726360471580392266377411c826904d63584726914b8992452635d9216a2670aac51543938bda17e4289912d055a1a7c55584fd1af200fc8998d7f0ef61aec2578393135144ce2f685f90a260ab455584fd09f235ec208879b155e1dfc6c4882910ad44b633c912d056228aa896c1cd039235e46b8869d0472099c134826b1aee35146bf80330992015c3bd86bb0dbe270c4e4915924ee125c03d856102f6065c0998d6ca24b360c6c086951aea35cc6bc8063095e448a88bc1cd039e2a8c5508028a2070ab46b850ff839e073435b82170af600a433c8d79047212bc13492d91a8915ee0158045009635146b684c90af61b7c2b689c91b0a49dc35890ff032e35dc13390f8a1ff01ec02b8d78a1fb185421c91b88f43161c3d092aca1f30dec11b50ef84960f9414750db8912165a85cc6ad0aed4246449843f0c3a3f9442a87df0fe11c2e38585faa0e3280c0238faea08b08141038b06a03b059c0b5802892a3188442381c50c06254280dc3811fa5406614e8316a02f121c28547f18e4a1c6c34847e38fc61fc4348501588ba18dc0b691b49a63187c3108d30a02711740ad81ea880318dc0ae81ec857f18dc0ae91b485730afc20082b89fff170c7dd4ff38c664c6c2974ff1966207e45a54eaf9d5e12c484d407d8f2a01f27f0c4c309823b0a502c617112a1f9c7f2412182423f84502412182422ef27f2c43f10a53f8e2a985a70add3f860908b4d1d062ef40ff8bd09e0b18747824faf8c3a3eba7efc80b08be18e44374fdb837e207c1e04fbf88460c7c7df4fd98c3a10fc44988529fab187421f889310a93f4e358823c9fa318748944fcf87ca09441444fcd8c6614ba18cc8090c6a21ba18ac319082a0c527e2c12322e93f06404925a9f7f0a5415d4fbd8e52142a7d9c24b07811d463a88fb29f77048c2bc4fb582c206fa7d9c46310e13ec6307862f110619827d7c43f221127fe21f8a030a0e46aa44fc60f113d189e307925c8243189c09089ff16c53e0e1fb8f1293ff0fdc7898bd281fb157407e41218c4e2d344ff8f8302413d0e2418c9388aa0d225eac3fb173f225c23f4121992610c45bc861d0242225c7a1412199262f4430e93ab02422e7c50180a908623ebc48d911316c60fdc4f08f73171a2f5443b8f789f5f109c7838b8d16c6278622a89e0992f2244219860f192e214a7c3c8a312e93e161fd8f169f0730a43134f8188662152532c60f086629927bfc89d0c1e197a7bec321052a1c4c05882ba9ef31cf47bbc4510c52218a7bac62f0cbd3dce22c888508fd3dc627980a69e9b14dc3c64f4b8d5e08e27a4c67f25393cfe14a820a9e7b03dc5e7c7cb0abd2ebe1908c1892db22444b64627912e3cfc2188f3d169a27fc4fb8b1703fa2de45e98b6317a22ebc1fc8611116a25d4225848308fe02a47a18bcf063a0cdc20984590c4e2e345ea82950e7a1fe44328a07132a3c1c15c8427043a2e7c3f483849e8f0fbc23f4f438e22215279fcf3f16993d06405886e9e7f2c5c0fa8b329e7b2d3479e81fd162d3cf65e888a1169a2c5c0fa8b331e5f184492e45e19116457a27fc4ff0bc2193278cc73d10bd3c5e218847e9e2b248c45f81d49e27226c1a184829e1b1ac435788569e170cdc2404f098fce214a783c29506420aea782c43f10a93c0644a865e926f184444f491f89d6142a201c4231e022574239840508060aec1b68937123d3c064ca89351e013c0e21f81de9e030aec203836c9dbb225476dc7e910a53b66356807c8e4f095c924471d8e4e1c743484ed7888e218244fc89f24b93b563088ed38bb222546054ed187f6320a16ac45305a927fe4ff8b4c8b1f23a42c74ecf912e10bc1678c389d9710bc44b82ce9a6710f46994ec78e7a218a762c251077527fe4ff81ff17a227fc7418a0493ff27fc5de4e838bb2397644a8c269cb318446054dd7801a006431585c70b2e46540dd4d338c1e34ca32ec54d0cb9374e3a983129a77156407e4d3391323022668c3fb08f5332644e8c38992f1164317847f103621ba606c611181930ae22c842f110a0b3c24049ff885e30ac4ff8c83112e0b3c649cbd103f22cca167ca030c3a0b3c42a4c83912e120a63fc227070927fe1fd89fe928f10bc1998946987f15542cb4c3d868230ee4508c3987f6120a615c9ff1853228c2ec8c278c1e302a611c60f12e9308631585c70cbd306639e878c982b157c01d4c0f8c22228c606c5d9181718b432f49ff93fe2c5a50bc611142d30263958854980b22842404bf988b22916445848093ff05ec4ff81fd03ea07ec5998bd1177a3f6c52282cf0c22299645188548f1b1e344314a4583ea2ccc0fe8bd102f627fc0fd8bbd0c5a291252dc8a30901291630888a30cbe120c4198852942f229492e4a05969a07ec58b49ff885e10ec5fc89ff040207dc60249ff985607d464e4971908e1fe41a9897093ef114c4fb49fb88a610cc4fbc3e308fd272e20c82d8933b11ec4c9c41505b1261e097910892eb)) (q (ReplayFast.packedGroup 6 0x13f428986df0566373c022804b1aa236940bf8e01098e066408092f312dd05fe0258da5008a354401581c90bda17dc55489c5092a25944b4896f223a234c466817f046e1ac4704857f0ada344c63b810719e105fe0258da5008a35440e5800102f605fc0cb8db71bf649a4133838f1bce451c6fe4aa9808a3544025841108362aa42648e03107631741c34aa9809636940228d51005612544b4896f11a623345548cf180ee001c9954aa98096369402281911aa11b7e2f685f90a2615cc6ba8e0509fa0e4c208841d05ba1b7c022804b1aa22aa4678822d19793176263882f1c012aa66d28aa9138a33da36fc5ed0bf2144c2b98d751c0a13f41c9802b0822107416e86df1aa2373c27e869d0446242c8bb8495138b12c46fe46df8392317402181d31b4915ce1c98411083a0b742b98d81138a35840229103008636bc0e486de99eb072c09049c58ae6104420e82dd072600ac6c089c51bba012c67a8e4d099234d490b8e2a9a6b1aec7154cf599ea33e62588e2a99eb27146ee86ab1b5e33d446288c3119245648eb917f0442395c71590031be609ac367823721f227b41af8e19071e065c1ea4cf580f2015c71549c58db6242c93b8e2b00ae12c403c4695920e234c2bd851f1a8d15ee04e80b68ae7104420e82dd072615cc34a857a93031964240457b930215ea36fc1d3165115ee01585f90bda351402280430a26440c6b886df1afe15ec4e29167105e35b42f685f71afa15e42b48cf8938b35b42f685f709ae1e6c6bc8829105e36246be85790efe12b42b48d348af735b46b884110bda106c2fb8d85071615fc2bd46df8d3a1dec4d4890d138635e425786bb0dbd1a564e28d79138a0e4c01584110bda1a546bf8cf5097635f4417885699eb00ac34a8d7f00ae01e44629159121a38d46b8869f19e938d6015804b1ada1a7408082211afa20bc6c24cf5a20631246b849c58822107416e89808d2b015c3bd8695097a1aec4e24981856217e42f6898099e7133c71444cd99e638942668e2699e712dc25d8e34983711b467a4aa9839231742f685f7021a041c67c8c1b0ba615e2543c46d1971277620d85f7075e43e43e8457b8ada0dac67945738af60e4c2b98411083a0b74170802b13ba1dac5438d45008a440c6b8869d06563124496c90d125927762fc85ed1b060ac44c0c51309fa2dea2b9c57b05c20e4c01585732206260434f8c49120e24bc195877b0ed61dfc7278d831cc238b402b8409097620d47224573883a105c2bd83130726104416e85f90bda144c2b946f792f227722b9c04b05c200ac55485730ed6395437b84b11af139563b58079118a230c463915923ae24bc19582b11ada1a7408082211afa361487f882f1afd15ce1708d83056213f465e826b1c9e1dec264857299df05bc1d68da7032e3842554c0571af238b4543c76b0def0ac437b4981a20635c46ef876b0def0cac496852d137d15ee208841d05ba0e4c2bd86f7220626046b8869f0ed600ac6248907125e45d45388d6a930317b42fc83930a26104420e82dd0af61bdc88189810446241c4e789be94e30ba41954981839e072c27e8cef05d203b46c646f7a206377c37b8d830bf217b42898a868def1a7c6c18223121645dc6c1802b0bf207242f6851309fa317424a84990dee358c02180871b62042460d46f7896238b22bdc3930822107416e85f9039217b402585130af6360c6d884fd0562074c62e457b8bda17e42898393008a104420e82dd0dfe1dac4c08a711a8a1a7437b8d7304be1ad4367857b1afd2a1e27e8cbc94e30ac45ad498180960114015822d13020ac40e484fd0d3a26fc6778c5d19e227441739177092a12640868da31a9209ac2648dac93031dac37f80451a8a1a7437b8d7304d635fc35b857a8def0b9c361805513be09121c9c411083a0b740e68417039e0e4c5548215043a45b4899802914e22604158912d1b0635e46b9912506261dac1738d7f15760a0437b8d4509622ad24c0c5ed0bf2144c20e81c9082e360472a8e2b13020c4c6f982e7157202c453a49818d8200e4134826b1ac239342588057130129c6208841d05ba2aa40e781cd042a00a433c823d22da072420b81cb150e29c488881f715492aa61c98411083a0b740e68417039e2aa48c48313042e00a48818a2aa31345d48c0c5f90be614ba881d181220636028c2c5f90bda144a8c0c2ab056237728bcd17905d20b946fa51798bf217cc2f685f71b1e0b9c6ce5175839e072c0764aa98822107416e85f90bda38145548d748727104420e82dd0bf217b41c98e051aea44cc554c5131b9e0acc55451339aea38142fc81cd0bda073c10a80290a2613f451f43938822107416e85f90bda0e4c899917522f245b428991811ae635ac6bc805b257612bc2588d7f050235128c0c2b1155145e620b8411083a0b741c99175062244cc2fc85ed22f20ac42898aa989fa2aa28bccd731ad635c417282ad222d45b60e681cf22d945d68998411083a0b742fc85ed0a3e144428f9175056245e28bac51f1af61e048ba8d71055a45e68b38aa8a2eb147c0e681cf03960854014916715de1d4c076516d8472085433c8028955307340e78aa9155600a28b3c4f909fa35ea899c411083a0b741c981cd039e44cc0148411083a0b746f982151bba360415585f90bda1b6c28989031552447427d8e391c56) (q (ReplayFast.packedGroup 6 0x3663c280d8876307340e4804b026506de3829200820338c471988151c5d03760808e03036e03746fd83b11aa213440d1800124ee27246fe86bb237d0ec60808e03036e03746ba841d082213141d88215042e0b5c6e78de7051600dc34d86bd0eea1b8454889c30162456424a43b1836e037425c8dfb0822105c23d83b08973040470181b7098a33d21d8c1a1039a073c1d884b90052022c58544b98392072c52b8a5903ee29721d8c1cd039e02240468183944e00a206ec1b70202380c6ba81cd0392073c0e5818301ba131425c8e0b076236dc2a081210d7206c40468da503a61dd40148a810b1237f23bac1c914dd1ae60808e03036e13140e581210b4213822a0cd750202380c0c181b701ba131425c8e0b076216842f985f70b2d0ec60bd81cd039606ac1d88d5102f200b42c18dfd0d76015c3ba8076897316840e685f30bee072c3fa84b907d216540bc44b98fea16842f985f71b6e16642c584b902f616846fe84e100c21e840d885691b4912e60e681cf15c62b9401440dd830606dc0808e030d3203746f388a91c16258c6db8541097237f22a0c6990a821ae24b1ce0b02f606ac6a884d118ba0002454c3fd075d03764b18db70356069c6a88da509a2015406e4183836e07340e5818302e205bc1d885f70b4249820c1c1b71b6e22a42d081cd0bda17dc0e7899f1b4a15e42b4818314c62984014499f839a07242f685f702664e4409848a99b6e06dc0808e031152379c4b1c4c50d7a1a643708541938627248ac92770a8235440c68000915336dc70188a900864ccc2a08da51c1625ac26285690306162c4cf48a99c0600ac6db85a10be617dc6a884d1031a22a470585990b162c72454c001118a4564948881b1c11150602189631b4906de0808e031582040470185410d3200ac7008d750bf207242f688a9008a010c3c18dcf1b4a37fc2868c3709f625bc45c8225238237ec0db8aa9020e315c0458c72955330440458c32915304047018541005635444548aa900f1317693b89c90d731ae43704aa9a4ee272434c86e10d7637f2454c0571bf915067008dfd0a82040470184af0f06354402b86bb0d3235d401c8aa90ac222a424b4aa99c0215040808e031aea2aa47048dfd1c0212bc3c18d5100ae1aec01c807924ee27246674ac1895e37f2554ce030d3235d401c81cd039237f425788331bf61e0c6a8914102f6065c0998da48f07072c26a81208d1b07340e7868b0d1915060808e0302fe10740e68411039e15040148215042e19ec34482d71bce1af46ff8d750bf217b428684c104c21d9439b45419bfe04047018d7502fe17e40e485ed039614346fe8c37098213ec35d915914fa2a2c4e185410f06383c4248ccf1c11150661b896912fa13ec26081f90a8104066ba85f9039a17b40e78101155200a45608dff0a1a2b2e27d8a3e958335d40e781cd02022aa401480391bfa1a1c338817f0d4e107420887a7072638042568acb05ae373c39b86a509ea12544b2896f23ae233462e8d5122762b0470588251bf531760e584d702412b0602b8ac0959737f47008039159637f426b8d5100ae3804256803909b231645608dfa98b338046fe85f30bda17dc41888251c1215dc70585950ace161c5794acb895a1bec7fc827f0502379c6fd8d5100c61364560c1a300f52af61cb8aca955310442f68aa904ce3802554c101042e379c10a8dcf082207340e484170bda106c55488531062205c3f387e91bf60ef47058139072e36941b28abc9553168410a8dcf082217b420d85f7105220dc70485771bf60e142b38367158119c60e681cf25c5136626388c5118645648eb8ffd2276382440b8e0a833f150c37d4101805605fc35385f9083a10442f684d91c0204043c887050d96067c6a8804500860b5c6e78da50e6e1a942b484f50a1a126426b896f0df622e4143803d1bf5067e08086cb02fe1a9c00980150e0a1a4426c8e01098e37f40cf8057098e2314461915923ae3ff49568e090f8a382a080c4d91c0219c46a884c71c0e00ac0bf8d75039217cc20b81010096373c352819f118a45644868ffd092a312470480b11092383c43888171c16216c62c86f918e9067e700819f0001040626c8e010ce23544263802b1b4a066400088c522b20404333915d1bf919c626c8e0102fe1a9c2f685f7008636942bc85690ce21e9c26b8aa90d9e4dda554ce07083a105c6f3831322ea36441778b908ce3136470080431b4a15a42fb85ed0af201146ba8dff18de13ec5548ce489b300ac26c86b50d9637f48ae8d510086317226cc02b002600540bf86a71aea1074208841b0bee1364021804b1aa20b5c6e782110d4a31dc7038d1319e237fc3d3882f0df6208c41d93031c12382c6fd86fd0f861afc46d88b90ce133c62618cf09a2712a4678c8b71bf931de35385f90bda1e4438286df0e6e134c28644d9805605fc3538d750392369462e87910e0a1b7c25484d309b237f46ff8c6f1aa2013402b84fb0e6e01e41188229118a332c62b9159021a124a62ece071b4a10442f984170bda106c2fb882f106a208c41d8e090afe383c4388e0b1bf60e1c2b6885b06d2345a554cdcf1b4a104420d82871bf60e0c1b28ba08dbf004c00a86a7083617dc2b9c7910e0a4c0c37d4393882217b4133c82f106a214a0bfc5731aea38141c98411083a0b742fc85ed0d3a) (ReplayFast.packedGroup 6 0x1a9c39b86870d1200a4015819f01b2037420e841710921ad425484d30d7245d417083130b1620c446e8a8113ba29ba540cddf05fe3752537c0790002015c0d18e2693bb231c49789dd1b0636243b992be93bb231448686da91bb35dc7088dd100ae1a9420446b98be603642fc852e8d6b20bc0cf83698396291c090419f81b235140bf80dd1ac61a9c20e84170bda17dc0cf858b1a9e0c4c173836904fe43e41048d651a9215fc2b68cc286d31e9c2c58d4f05ce166442483688b33354c20884171ad211f43b9846d1a050da66a98215082217b42fb8d6510a6166435a804b045a35242bf856d06d233ea35ac7a7039a073c014911715760c9444b8ab08b33104420d88dd22da012c1c3458b8822106c367826b11ba45b44f687e900960f741c3419f9ac61ae43d386a71a9a1ad40cf84f50e6e1bf435282ab04221b6c481858b0b3227744db86c11aa916666a98411082e35a423e87731835162e2f985f704ea0ebc250883b1ace352c2cc8d5b0b1633024eec8491aca1f0c40e8d668d7335341558d63083a072420b81cb1a9e0c4c17386db190a316c483892f03ee0c9a35acd4d0d6a1b3c6a78d5505ce018c34ac6db223e09120cfc6a5033e1602163c8371062214a0cfc6a50072242c8bb84951aaa0e4c2568d5a81b303740bf87050f2a0b1c06c86a700fa13d44ee86b9033e35146a682ab0db600dc34a419f833e29861c98a478962131c7134a11806200b46b8419f82fe1a9c03e87050f2a27740cf82750a8628420cfc6cb033d28460bf87050f2a1a9c4ee82170d96037420885ed083617dc5088853103a1f4451d86909423104420b88490fbe11f43488aa715a20c9457346b98d9609ac35c49dd8d9610442f984170bda25dc43f8853102e21ba06cc17f058e018406e8d7f1abe00b406c8ddb0d4a1f8c20480571c511f8e2588e2881b31e5438286af01b21abc3f1807c93b7012c80d47e38396150c09046b9842a10442f6841b0bee45b411b801500961f8c348838710a61f444ee886712ed0b1e0bf806101ba107420882d70d720b1c6bf87050f2a1abc06c89db0396138409049f580ae479c89d49db9c5200b44ed92c51ca5276e20885ed103e258e40c8852858f1ae406e806102fe1c143ca8411083a0b5c35780d913b6258c0bf87950e0a17cc20b82c710de20d46be8e271c9200b496242c78d961d8c4bb851f05c23fe42698d7d1c4e39246cb8057058d276e365817f0e0a1e54208841d05ae1abc10a85f3082e17b44b189db10de25dc42987df0fd21a4400a85b893b717dc2d085f30b2a1b2c208841d05ae05fc35782150f2a1c142f6841b105215dc3e8869110fe25dc7fc85491496267e52385a3148525de20e84170ec6147c1884963882217b440e881710a51ae606e806102fe1c143ca8411083a0b5c35780d9039e073410a84170bda17dc6af86cb1aaa1ae46ad8cf512c600a4348804b045208c46a485790ad2267c6a7806312ee20744128d6908fa354c2368cd692ef356c6aa81c90be617dc6b3859512ed267e6ad8d55039217cc2fb89ed006a20146a38d670b2a01744bbc5870f4234540838c7a92c71ae46ad8d550be617dc37c89631ace16542c38a9c92c7356c2f685f7102e15dc6b2856715351ae636586af042a1e543828417083617dc269882310761bec7fc8d671aa60ef49818abd1a9d036610a8411082e106c2fb84a90a7635546af84ad0d961bec7fc8d5b04fe20d441193031a9e354c1de847d1ad203646b3453b895208542088417083617dc25884c71c52389c36586fb1ff209fc41a8823260637ac70883bd08fa38cc71880d9872e11b4564406180c21324059c4af1aa9018606e80610a7625dc01680b3229200b40e681cb1c5a466c34c89c31392456493b8497000201e42b0817b00aa014c1d88deb19de36ea059c06101ba258c29d8977005a073c0e6817f0d5e085406c81c90e0a1ae434c851f1b26027402889e5118a230c8ac88d1223a236424b849513b6036c2b084f51bd60b8439b86d304be0a8c1148227016600a409c8da70206043450888aa8d73018435c8977806625da29dc0610a7635c40188977a29235e229dc0dd00c200b429d49638db222a60e5877589be04822a0c8c522b230da06cc0dd00c21d9406c8541005a1dd429dd1490db217e42f985ed0bee4da416f89f500aa01440298e2d1bd6364c6dd80350a760eb414847758db217e42f6850d09be00b43ba8e250d76015c4bb4775842a07340e481cf186e13ec130896f15c2336c63986bb119a00a41168001009634340838da68dc302ac45345418eca35e435d8057006625da06cc06102fe1e543b280dd0bf217cc2f685f701b2150435c936913ea38b235cc02d229115066b88d7906eb015c1ba40d982fe1e5406e80d91b0635e4019919b00ae468206cc7650a8238b435d80d88a831d9435b80d9805a1a649a389c31392456493b8497000201e42b0817b00ae0ec40c88da680c3036426880610396152c09044d18bf217cc292406181ba351406c8d631aaa03546a38d6300c2134224fc0632245018635b86d9039a073c0e5919b1382475c251849f00c2160c6a5817102f243bc07644d19ac61dc45b640d5813a035206cc17f01b21e4c6a280dd0bf217b42688d570a1a1e1c27d8bdc81b3351406e8d6901b2355c268cd550973147c98f805d1a8d)))) (q (q (ReplayFast.packedGroup 6 0x13046ed46e58bf217cc4be41b181561a5420e82fb082214f416b80610bf207340e485ed039e14340d886e5005125f6967852a8dcb23444be4695883a104429e82d7015603740bf85f90be617b46b98d6b0a56143434a92cf0dca35fa45bc87f10a51a562fc85ed0a1a4b3c2608d7e85f717e42f985270d2a104420e853d05ae02ac03080dd02fe17e42f682fb09a21c3428684ab0392072c45b88d1024125f65e58b3301622de2468c08b164e2d940588b5a916f07340e78029116e0aac51448b7839e072c6ed878701da1d4c527470d82fe104420e853d05ae237217dcd7318de1b2425582fd1b064b3c6bf878705f51a5610686870822107429e82d702fe19e42fc85ed0a1a1cdc20b8dd322e914f62fc85f30a4e02ac0e781cd0bf217b4286821500c2011401481b10a7a35cc25586948d73299c54181f515191a563648063039e072c07682e1253114f60e781cd042a011456580288363018420881c9082e072c6bc84fb14fa2a2c0e981f503ee369c52f8ad3036211ea055c0ab1c4914ee0e681cf15222a4c01444cd83a6314a077c2d70e6d03663b2879306560cb471f82a3055611b40028e13008a09f48b640b7895e0482055cded00c207340e781cb015603b417080b7042a011401486c900c609145138917050225e471b84af200502de36480631af6037434a8004815737b46bd806101ba10740e68411082e073c1888d9505ca28bc5168029008a0b5c00282ab16e1018606c80b71aae389402b803301ba35ec03080ab0bf217cc2928527099a4b446f680ef0d720012266c0d9016e355c06e8061099a02aa05bc17f01ba018406c80ab0d4e17e420e84110be602dc27a853d0066149429387050f224b3c16b853b01de13ec6bc92d11ae514f605b84fb1a8902de0bf80dd00c2036405585f90be617b43868d451aaa22dc6a6850d007212ac26892cf0546149c05b87891ad221246b286a1092a25948eb90031a9e03be1358034816f12ac01c853d01de260c00388d1016d22de06c85f90be61494208841d043a0b5c06e817f00c2036446e80aa858f10442f686fb058e0a22386c0dd00c20364055870d099b0e4c266470d8e1a35e402b803300f223148ac92bd09291c3606e802d029e037406c8061015605fc2fc841d082217cc2f685f70e1a0b5c9b488b713411c36386802d01ba036403080ab0bf217b428689dd14de09ac13f8deb1c22015403c88c51186231c8ac911d12fa125403f86a102021e2429e4a6f839e073410a81c9197a336c62b8a9909ba00a402582311b4e332c083810d1822174c67249dd805a015c8f38057005a01e4462915922e51c3606e80d902fe018438680aa9343377c46ecc6f259d1c3615185f90be617b428692cf0a49040e6ef8e1b041236c2055c5f9039a07242f681cf1afe357c71b8e29005a12dc02b84fb0e1a0aac6ed82150a1a137c6398adf15c202ac014804b1b5a040c249c8c500f1040e8ac88ab0206124a386cd7f1abe38dc71484fb00ae12dc01685f9039a07242f681cf0e1a376c10a850d09be31cc67b8ae10052012c1188dad1a1a041c086807723ee124a386c057096e00b435cd2bd08111ad63ef8852829f130c0a745998fbe1f42250c6a7083617dc3828691106220943e8430380f247f4475414f8db6453c46540d980c2053c6bf80d91c9e38a43608d5f005a45720cfc1cd0392012c1bc81b50261053e06c80dd02fe107420884170d4e1e9c0cf82d7029e35146b184a11aaa0c0c135827f1a9e0c4c17385990d6a12b441a8d5a8d6b03548ba8d468607358c3608039083a104420b86fb0952134c06a8d5b1a8e45d418989ed071e0c0c6b38fc9103a20944088d4b1ad211f46a985890ee611b469743038df612a42c383031aca20c41d48d5313423522250cd63083a105c36786cd0ce2353c189804b05ce128441d88350b3112866a48d671aaa17cc2f685f71ab616542bc85690b0e34120a7c14f0d710da66b98df51bd603546c7414f94c2104420e819f05ae00cc06c80dd082e072c09084d322ea0c4c367826b13da0e3c1b4814f00ae014c7138e2f1b763ff4250896f1c222334537414f8bee17b42bb826b00f2230c8eb88c522b21ad47fe814f1c5d1ad6464917f118a456472389dd04120ec43868e14829f3ff49568e5f1cc61b047e4814f1b8d0da613586cf13da07342f98417083617dc0e58831102e0ea41df8595038205c20cfc0d902fe067c1b485430f4e1a9c06e841d082e1ad418986cf0df609d446e8a80954f11ac2388e20950329848958bbc91bb104420b847a8d6b036406e88dd22ea104420b86b50822105c9128b5c91bb05fc3d380dd0b17162c46e8b7706422f1a46ec31f06462e0a2c5cb710b162e5a35ad1790d9e097c13a847a86d310442f686b510a620dc1b4458b864a2e2a1b4c17f0f4e1ad40e781cd0d4e1cdc3438689005200ac0cf80d9083a105c46e858b00960c4c540839306d12a0625484d322ea2a0446288c322b2475c4ee8e2f1cbe45ac6cf4a8180f229bc02b8e1093bb08847fe8daa91bb05fc3d385ed08221ad40e781cd0d4e1cdc3438689005200ac0cf80dd0392106c2fb804d070a27742698577026a05ec25484d311ba37646f0800123ee3ff24eec4110d6a05fc3d385ed10a622542a748dd89a6237453788c5121a236c36d8d848d6b073c0e6817f0f4e) (ReplayFast.packedGroup 6 0xba46b180d91ab6351404e807504d6357c05984b880eb00d40378d4b1a8a3544027800d1a9a0aac01b80751a9206d41c98290836b07340e481b504ea04cc6af85610166044a03ac0370556084407888a712060eac03a8d5f04ea354a115c035011601bc6a58195839647320c1c035011601bc6a581cb030609348e640ab854602aa0c1c035011601bc6a581cb03ce2d1206cc03501b201bc045c08b1a9d03662d085f30bee072c6a5859703ce16245a940ab85563d2c6a6408b806a35443648d45013a013c4b340619012165201ac06101b200d4046808b039a07240e781cb015600a45108a1d03ea2862055c061006a036404681c90396286c50f81f5144500d60bf806101b210742088417015600d416b822b04521c8c10a827d0ce21a34348847b01b900d60bf806101b207340e78035042a1abc022823d0052105c88880dd8392072c50f8a2303ee28da01ac061006a036406e84110392105c0e58183068e0aac1b78043010e36840e98b25160e07f40fd819516762cc44c08dd886df072c09080dd055614f41b780608a7b018401a80d901ba107420b91750a3e0c4c46e82770a790dbe0e581210bf217cc2f685f71b1a0dbc6ec84ad26d10dbe0e481cb184a16746d08db303a6079c5924347839a07240e781cb14522d0c5948a2b005207d40438b0c8307072c090834700c2036420e841706de060c189436f80c200d406c841d082e147c188818384ee060a1a3c17f00c200d406c80dd0822105c8ba8d6b068e0ba41728d831ae61e54885847b0b150d1e0e681c9039e072c5178b2b168a28b40fa8029010e2c3a055c17f00c200d406c80dd083a10440e481cb01560114021808705ae0d1c03e857122ea0dbc6c18d6b05d22c3c59581f516890dbe0e481cb0afe0aac5a1836f161915fe0e48ddf1b1a368417481d3165515c60e58121006a05fc208841d00c202ac02282d7068e01f406c80dd082e0c4c13b8273030611ec26682ab11ba14f62578dda899b07240e58b77168607dc5944347806a05fc1a387950f56018406c80dd099a104420b81c9039612042fc841d0be614bc8ba831304e62a9c29dcff1178913362a6803486df07d4594434782fe1ab43538411006a17b42a788530cb2072c09080ef81de12bc2628e2681df0d1c71440ab839a073c05586790cf600a2055c17f00c200d406c841d039a10440e7836f00521a1c05587a7050203ba055c4cd039e07341b780290d0e05fc030803501b203742088417015601f439b87ab0a7609cc134847d0a7a23741558ddb1ba23794257846d15a114f65538aa48a7710740e48417062645d48bc8a75222e02c455c40ab899a073c0e6836f005205fc030803501b2037420e841105460b5c134827d0a7637c471486c900c602ac28f85851b3102ae2fc841d0be6105c055453b883a105c29d831322ea45e455a84af1bd6364c71692b70ee247b4538453b883a105c3ca851f062214ec2578deb1b261af42b8453b8822105c5738ab5064611ec56844cd839e07341b780290d0e05fc030803501b2107420881cb1af214ec16b8281099914ee0e587370f4e133605b8d7e86df05fc01a80dd083a10440e48417042a085c34482d70e6e01f43d3831322ea45e488b8ab314e62adc05881838a7635fa06cca2500c207240c18045008603646b891d31b41036603081830822107402282d716b6010c06e80d9055635b206cc411083a01840c1804505ae010c06c803501ba07240e5836f099a0224090853b895e35e2266c5ed0bee026426a85791afa06542b48c1286df0aac2664183839a073c0c141b18b122bca06cc1b101b235fc06e841d0822085400982d71bb60aac29d4347895a39020d8c0d91afe018406e841d039a10440e78a270052011416b836f1bb5036601a806102fe17e420e85f3082e1a9c3d384d70df61b2c36780ab862645d42974059912e120201ac0610156134402c80d91c6e09dc01a40d980c202ac10b81cd039e0d1c06c80450305036602c8d7b01ba02ac26883470da6097c170806102fe1c142fc85ed0a1a107420881c90bee0b5c0d88005075614ec65e8907008623444978cbb01b2122c39b8cbf0d5a15fa1a3c0610156085c02c86991af605fc26887050bf217b428680dd083a073420881cf04e609a416b81b1000a160448689c3068e00a433c8e250e6e12bc35d8765268d0d1e0028e130822106c0218da907060d945b9405980c202ac06e8059068e09dc134853d1bb638a427d803905561a9462484ab229e125229ec5f90be617b42fb8787098230dc130896f0d7622e41d59368868f02ac01a84d080b302ac2688059006b00d4106405980c202ac06e81cb04ee09cc1348d7f1aee35c426080590116048202cc03f0d3213040e681c91af21aec02c89c322b2243424b8225238215841af81391ad90bee1a38906836335ec15580048157107420b81cf039606c4055831301d902ae06e80ab0a7a0bec386869491bb17e42f985ed0bee35e415593688d2b17e42f985ed0bee35e49b489831c5106c6208841d0a7a0b5c05580dd02fe1a540d8917911ba1b944be89838756242c8bb8c3692fb36641728df08dcb37341728d8c83631a5420b841d0622104429e82d7039206c45508a73016231bc55b41b18156037434a8417083a0c44208853d05ae05fc2fc85ed0a1a06c43728b710556)) (q (ReplayFast.packedGroup 6 0x38ac0d180451ac2051c0458e3900ae01dc72184d31c9a1aec0cc81b184ca230a0ccc147034601146b08057005612a403c4077834601146b08057009636bc01581470952066403b81a3028e01142d084e1009636bc2b48d610332015c01584a9118a456411083811cad068e0a384a9011638e40d88e4d09ae134c6b08e431c5600cc02b82c9071a08241d48e1904d6068c03d86e31be50e360a384a9036239340458e3909a6390c71584d71ac2015c1648daf033215a41c0c8170f420022164c08b1c72051c0d88e4d09ae3584715805709a6390c2548e571ffa25bc46682c925da36ba164c147011638e42698e431c56135c6b084a91cae3ff44b788cd0bee17b42bb805700660ec40bd807a836308540a3808b1c7207342f985ed0bee073c1648d6109aa390c71583811cae15dc2b3838d0762020c0d280291b86436c0d8438d811638e40a382c91ac213547218e2b0d760e321c0c147011638e41648d611c561aec26a8e4307020e364778dae870307340e483a90702023409842c99c561aec02b8033028e12a48f44265a3ae0b220a3c1cb0242051c67c8d60832b1aac3da827b0df5051e0a3800d00ca01a40338d9b1c56370c25784ad1c9a390c1328281032909966e181e71be6107420881c9082e106c0e781cb04ca36041c680c71c320eec16c8395050a31f2132c1cd0822072420d82651b5e06cc09981310aea20ec1c2426583ce07240e581d31649051e71581471c9a05fe0e580b6828f05fc1328d61028e053a132c1cb04ca38aa1bcc8df09ea0332164c4b1094509b601981c9019a13d467c88de82ff38ac0e58121011638e40bf87b5096235840a391850132153c2ec84ad1c8509962588120829f01040494147883a10440e481cf05020a1401a82d90082031a056ce57102e396a045c5310bda17e4285814f1b3602b46ee808b1b02051c91082a300823584261805103871a9401f91f91891053e0a78e050a62070c0368df31c5614c40a78e05038601946b084b7015a087c6ee41c38bf217cc0e781cb099a03b20a7c0ad01163604298841d08220c7416c81478bf207242f6850b019902b60458d81009214c42f685f90a164882045c53101520f146cd814f015a022c6f9806d02fe099429540ad86f2130c6b0408b829e08541bc8d61078a366c29885f90bda02a428881cd0392073c0e18e4d011605fc13d84fb1532315c014804b0971022e016805500f2230c8eb911d118a08fc10985f90bda02a428881c9039601ac7158dc301161b248a384a504fe05240a38c81188602b445541c386f2358401680550a8201e20a7c3791ac200b41e28d43038637740a78e4d099e1a6c1368df300aa271c03c82df059109b61bc8d61029e393426783c51b3602a4298806d02fe14ac1368e19033a1504000452b80da49ec268414f9bba0de46b0802d078a366c261814f119638144b78f45119a37cc02a807886f30f146cd85310bf202a42f9806506f205fc266c3050a4912e60e98dae878b034c298820c86f3073c0e5806501d90dbe25b8cf2830707240e581830392072c29d434796aa07d459d43279c0612f46fe4261895e364a0dac5ad028636fa0c1c183164a07fc59d4183840a07dc5aa40d98392072c5a08b2701b207e45b540d98f2617cc2f68660815717e42f9852a811737cc6e18e2b1c3238e436484b723fd01d601a80751a8e01b46a7806b1a96022c0c180d904fe354c1ca8d451aa202ac6b082b10822107416e841b082e0eec5ba40d9830600d403a8d4700da022c0558d611a8a35546a7806b1a96353414482231206447406c9146830700d400680751a8e01b40458411083a02ac16e8d611a8a35546a7806b1a9612146a68223120644744d891471aa603661ce88251acd02ae045803500ea351c0368d4f00d6354420e8417015603646b1831305ce1dcc0c1881d1ad10366045803500ea351c193806b1a9601b46a78d551aa60e544d8891712f21b240278c35094e12a42c481b51ab502ae045803500ea351c6aa806d1a9e1b240358d4b1a8a3544027800d0be6105c20d85f704c20aac0558d4d04fe354c1dd8395068e1e4406c8d5b0b2e162468f43479a9e354420e84171ac60c4c173927f1a0211b43d28d68864f006c00e86cb09410986045803500ea351c0358d4b00da353c6aa8d51009e17cc2fb822b1ac61e4406c8d5b0b2e16245f440d9811600d40da84a901b108ae173928511d506d6353801b003a106c2fb86cb0ae50366045803500ea351c0358d4b00da353c6aa89b31046359a045c03500ea351c6aa806d1a9e1b246a28d511abe022c6ab8787096a0982045c03500ea351c0368d4f1aa2351404582e70a3e358a045cd4700da35446af80d901160a3a0c1cd4b1a9e35542f98417083617dc6b383c50b3e16341ce8cfe8117351c06c806d1a9e013c6aa86c9048a244c497808b1ac2244448683ab1a9a1abc0358d4b001a07240c182a3047a0fc41bc8d4903a605f458341839a8e01b46a7804f1aaa1b241228913125e01ac6a581c903960cac19387870f0a11a46ab8d69099a089c0c18b25040a08045aa8b091bae19645a985891ab5060e0fb81fb07fa2c1a06cc06d1a9e013c6aa86c9048a244c497808b1ac200340e481cb01560c9c5a081f7164d01d603a8d5481170ac43bd832a80eb034c2fc85f30a4e08ac0458d510306) (q (ReplayFast.packedGroup 6 0x20dc23d41c3840a07fc5f940d583f22fda028c001058e1b3c03b85f90be609b4187852705fe291c03b8001058e1b3c2f985f9001a00d4136830f002a1a9c293850700fa014415187390092011c01580d50386375217fc4d30dbd035603b8079242e231433386c522b2243462480d51b410b1e163800d006a012401581c91b9a37ac02b84b100f2070c46282a322b20de216fc2ff1be90b1e006800100ee08fc02a8303148e0b1c16f82af22f20cac461911d11d609143648e2c865700ac03c42df8f4e1c1436589770ec209b2163c00d006a0c0c523823f009201dc00086a700e60b7c26e87910d960b1a193c6c925310c0e1c9800085bf00ac02a8079118644748eb88eb200638b2157c41d082e0c4c8ba426d8026005435384110bda1c143c88691099a1d8a01ec6a5007908861108b1102122cb2110c10d02162c1a000c00109921f8c000402f842a01240144001800200bc03980770392073c0e58e290442376c1698049019e141c3ba422180ae067c0238dad0d4a015c019807907a6231470b915904424a1c72888331c81067e35280330392073c03c81c3118a0a8c8ac89a3019d05be0d8807681ab08846ef8de31bc21c143e286ad240100060178001006601cc03b81c9039e05bc0cf80c90362031c13682a305a625bc06a930884db13d4251419f8a6209b20b7c00d055e05bc27a819f22b2128a157c049001a17e42f985ed0bee0a8c0cf890d135245249b4419f892601460e781cb00ae01540288deb1b260c3c076416f8392033206ac8b91351000601781cd0392072c06a819f00664524716919b0d32270c4e4915924ee125c03c80010ac2013c029817b1b7605bc1d68e11032e46dc6d3419f80660c9a06ac0d50d7a067c9648dfc833f035435e802f033e38b4157802b242d0abe03b81b104db01cc454419f8d7a01548f840d5805e01cc03b81c9039e379c6f58df500ae1dc41ba8dcd0d5e09941698049051e08f4067837b0a0e37dc6f68697129500be01a804f01aa01b401783c5033e379c6b9802d00f249dc4e4838c833f00d406a806d005e0f140cf806b009e1af4136802d1aea35e46b784a11b06127c8ff86971aee206c6c2426d8d7a00d40278079118644749a4826d05ce485c6fe426d8d7a485c716419f806a013c7018d7f1be2393c0168302805f035428f803501aa01b41b7802f1c5235fc6f8802d25a100be06a802f06de067c03b8705006a01ac036801b003a10442f6826d0d76485c01684a10da212e2136c035009e37f47128787055d067e01a806b00da013c170819f1c5237ac1369348833f00d4027819f1afe37c401686c90699067e01a804f00e6072425b826d2692379c6b98db505be1e1c0168dcd16da293459e8bd300f20a3c27188c3118e067c4978da3065603c4370426d806a013c48b927700f20004016826c896f35ec6f6802d0b764d221b7c36f1c6e12f471244a19afe35bc6b98d87097a26ca017c0770f2a1d9401a80d500d601b4027807303960abc250802d005e28446bf8d6f1ae635b425e86bb23fe35dc0cf84e30241128601a804f01aa01b43b280770f2a0abc8a584b125a237c2157ce291af2389401684cf055d035601a804f003a01dc2fc85f309421abc06a8e291bfa364c6bc809d09922794461911d11b24adc6f580db05c20ba471687050da6480425b8f490e0a006c00e84110bda133625c83818be6105c20d85f70fa2212443740d5806a013c06a84bd0d76133403788b30d7612f46b5920d0701133625e8035009e452c0168d751ad64aec6b944a38d32125206ac035009e380c6bf8d99005a12c403c88c3223a03546e0806f1be21b244de40d580ee380c6cc8d7f006a12c406a8e4f0e0a013c01680791186475c00d801d00e610442f6813d24fa01c472986d309460b8425cc4a5027512de3ca8526894b1c1443387930ec5128e258804f005a01e446188d9267d128601a804f14220f1403c88c5121a12847148dfd11ba26a46ea44a194220f148a48035009e28441e28079118a24347018ddb0db635fa1e2c4b1099238a21d8cd8d22d6377a193c3271bfa380c70386b7242d0ea636188eb048a0bbc6c8438d9be2466c6fa438180022794136436986d2379a183c41d082e01b418b825c84cb012413242c9882e17cc18388711c1e381c7bd8db704221b3c10b86a7083617dc70588310d7e216c6fe859f1c121f442c687c30d460b22183c6cf042e128441d8c5885931fec57f86fd0d2101ee025807a816702cc090426d830a35ba0ccc1991c6d099635782d30471087e10f81f703fe2a0a10fca7b03f22b62104ca8914da081454641b18a0e48820d1c735018d06662558e28831b1ea43538736828f474458340ad8bf217cc8e7408b8bf217cc8e7803480f70b2c7a54077828e022c71c807b1ac238ac26b8e4d00ee377435284a9200a051c0458e3900f6358471584d71c9a135472180771bba1a9401f84a9039a072424b92870ac236bc021813906be0c1a03dce2b00ae01dc6ee803f028e12a403c8147011638e403d8e4309a6393471586bb00ae06c203dce2b00ae01dc6ee803f028e12a40cc8dc3031a01ec0a380730b42138471584a9118a230c8ac91d71ffa44ec0564199828e01cc2d084e11c56015c03b8ddd007e12a410f89f500f2070c6f98e5b118a0a8c0378fc922b209c4136803480ef) (ReplayFast.packedGroup 6 0xa8c6a48d4d095a1fb2001c18b00ee07340e78051006a06c40018217005200b413b8a268007062c0e781c900a200d406382a300ee488427a8303000612a40e5807324760b84056813e80e7014401a818b00ee0c0c00184a901e2073c20e81cd082e0c4403986e5145a28bc0144073800612a40c58051015600d2028c003011617cc2fb8069010a020c03280670b2e105c20e831103962d745858b4116d2050c0598db68007022c2f985f7000600d4033859700a201cc6fe8db71c0203bc0a640738116000c01a841700d21074032831100e601442f985f700ce165c0e580ef01662d8c0408176816736d41728d8a80e717cc2fb80670b2e072c5c68b5d17262d1404081b5161d0146001803500ee09d402840038316022c03b85f30bee06c418180730ce201940338597000602ac07786cb230102ae0e781c9018e0a8c91084f5015901ce03b818b036201cc055802da44201dc0e781c9018e0a8c27a8303005a022c07780f102de376c056c6a5020102ae0c58077036202b2039c18b00ee06c4039827509a101ce0458077031606c401683032442073c0e480c70e661bec1439395039a10442f984170bda106c2fb81cb012205ec0398029015620a440e8577070a16541de813902f206f2055c411082e11f406e4073811610442f984170bda01cc32d847d030501ce03b81c90606022c0e684110be6105c2f6841b0bee072c414881d0aee0e142ca83bd027205e4106923b05c201cc51980ab1b7636d46e48dbf1b7212b495040ab81560e541ce8e1c815737ac6f78de91bf2368c25983b8811700040e5808b015602cc055808b0396036409084c1095e389206cc18b0156022c03b81b1006a065c06c8dfd095e1e0a06cc06700d205fc6f58d791b761af406c419780ca072c130812081570e4c00080771c06357c714818b015606c401a8d7f00d201940338df11b32370436480d9813a079c8c340ab8726022c0e581990241022e1c985f90be612a405580d909aa062c0458e031c52065c6f88527033f17e42f981a30a49065e0cb81cf0396018c9608d99058e03b20cbc06900ca37c49608d988317003402080348117062c03b81c9039e0bfc045418b811612a42fc85f301e2473c0b7c1c9039e032427a80c7054607340b780290d320404002878714a105be0e58217041a48ec170813f0d36040209fc5f90be617b42fb93691b9a040e0318326820300fc15740f19b9e00fc16440d9872600046aa8d5f09be1aec000807509521a6403b8507039206c40668049054635348bd8052815712a41c9800100ee03c40558d511aaa357c6a7806301b21e549618d6281b302ac1c984de815713540808077006a021403280d901550406080807681e301dc0788069006a0406020802c81e31d942548393000201dc0e480751aaa357c35d84df0a0e00b40668049268e0a8c6a689c3121a014a06bc46d15b501ce6f680051c7a384c6de8e251c761b148de4053807e1a9462440518bf217cc032852e805b07240e780c70e5a0322000c00114c20144016803301e2065c0b78035009e01e4461911d00a601b46f588eb0a3e38b2029c5f301e217b42fc85f700ee0004028802d02de35e40cb8033006a013c03c88c5121a1b6c9b488c922fe230c46c911d0d4e107420b8d9302060274716831707520ba46f580d70d9e09ac2dc806f060e2a541af8dbb071e0f744558e11027e0f52016c0f100ee0004016810105be37540cb8051042e01cc0e68411082e073c0e586a5033e013c02980291b763dec23d8e11024211ac0ce83d309ba29740d48da68203065c0788e25005a014403b80010d4e10440e48417039e37ac02a818b042a0994169827f019e00cc70884f500f223144619159223a1254475807f0d4238b47188e2f02021c143c886cb0f8a20543c4846d0d2211f456d418b81e237ac02a802d00a2067c6ea402d832e03c401a804f0036007403b80010d4e35e4016807911864474106806d1bd623ac71687050f221b2c348818b04d903c601980f0860707240e782ff85a6031a16fc26b04c9068e0e781cb061e01b407640f180a203c403b81c9039e068c064425d803a482a078c0770002040c078418b8e0a10442f6838110ce04ea081c03500361a9c365801d0e0a1a4420d85f70b32006c365801d0e0a10442f6881d027503c602b8079119245fc46191d7223a231401a819700a201dc00086a70bf210742f984170bda17dc16f831705fe1b3c03792170cce19b43608d831b3a3714204809d076222ac13585b901e209741af8103071e062c1ea42df806a01b416f42ff86d245e426542dfa5a20b7a13ac01b003a1a9c20e84170e0a1e4436586910df609d43b1826d0a3e093418842758be6105c20d85f7100221bc41487d084db17e42f982750ec5065e1368196859301dc0e481cf0192031c27a82a305a6373c35282af892a453c624426d800209b44118dfd096200cc9628e0a84db09b403984dc84eb03a4293426d9bfa12c4000819709a638040198dfd00ae136403c4197800233d426383931c01014602889c500a237f40068035008e01446d280491b9e00ac03b800100ae065c6fd82751bce0abc365826d058f0b8419342af9bce381c1578a011b2109d613a8837075e0b220cbc03d032e49e4485405180a2000453085f90be6072c2928411082e04842a481830902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115478549e58e5e1f9442740b58c3246ac429871f0e5e02d24eec729123d0c2e3f3830a93971f9c42746cf90fe1b3a4e4c3f908f9271e21988a6938b17542bb49c386b206a2185c5d51089017e185805e880f112439e862512e10ad62038361056926f622687f9244e068a4d9c297227a0b6402489a78d5608ea4d1c7d3107d26862ea883e930f013c20f464b85ba0b64024864a930712242bb47dd88723b6a3ecc43907de2e7a334c7dd0cd21f624c0c45506dd25f621182b6875f1d5c1d746e5920a1b94065497b8e0e14ba4bbc00d0265259e21c849310ad252e1c3804b0709241600b800d019523de0118015018d1fce21c87f30c2a215a478c9d50e7d22de3199134849f093c18a41698eb21d7c348416582d20594014437d88721fa445b40a586fa09b202fc0a500bd191630e81c91e0a191438280d091df1fa443f826c91c318648d5871f0c89237e2ae85fa8bf310dc09585f88d1b18ec89a868c872318cc1c8416d88ba05b22d3c6250ff2068c2d38553028a163a46ec45f1e811ac61c186b1070d1a5631d86948dbf117436f439b86aa0e6a468c7e904d9124e1c286af09250a46145829100d245a2107c20f083d232e26982ba8317113c492818a8b7704942dd42ed8892444c49e82ed04c5223e22c888e9193222c36748c78bb61bcc42242f5889e1cf417a48c588ae4452461c63b2241223e44785b886fb0df47d7415982b24d8a393c15f0e4d19160a680d10c7a1b4432248b38fd23c3a455c99308f922a600a80270265229e22b847e90bf0b4c1c248498be21fee05c80a68fdb14ac9b147eb8dce210a3f1c71d255d1f162e6859a8f4312bc74f478fa36a01ac88a4787886a04ac05f81da8f07444c0d141ef839607bc0f547758a5607aa1c8c4eb0a5d04461c881108e8f18cc29246d580820242175ca070345050e00780ec815718e407880ab10e10446224839705d60442036c15b00da050a33ac63b236a19d488a406d877e1b5412f806d03d508c621a823102560e0a3a2c35510160ef2399c6f905191cb603381748e47010416b470d88a611fa37ec45908fd1b9600881748dc701a44f646e1867a120a36fc1691d891b3e405814c8d871c443c746bf817e0b5a35dc5a7225d05b6408816d077d14f63a7853c86af0d5c0ba44b78c7a119425b435786ae03cc1c146b78fd23f622f1c5e310c11a6e21c8697912616b234ac41306ae1a3629591148d131cac449813e85db0bb442f467b8da2204a2bfc5db0afd19d60a9852a8ce31c4415d407581a21d0c03a466d8ebe1444294465b853e4b2a322d135027517e611683828b7708b41c445b98e9e0e7a2d6c72923551616032806b037506be0d791b48aff1be4422457582c2166a2b9c21b083515c60ae819e8ac70a6c20f4233886a08cc3f583848317062c179455b82b24d2a2a0c065012514f644391968a77054c69d452b81ce49321cfc63910e10bb620382ed073d144607492de89430394250450b846204941c444d9a06e3e941ca908489a7248447b44d180de097a267c63d2241133608d812b0051132e0ad819e897305d48da44b793fa01b49c444858df21212252c5c90b35128e12680850519128606f8028892f46d489c8174892b176c4224493870a0e1c0258238883b2c04581869088370d5c01443138626106c18b4097a27e025c20f441b80da27b21eac1e12212011c91b43d3910e040a1e2c4870a490eee00f81748773029415043b18c7a119443943af8eba1a4208ec61702390eb6443915e8753174c7dd439b88ba107a164c43705910e4e3488381071b09641de4381900a203c348437b8e8a1d2c34843798e8e1d343484375889e2eba0b7c87902dd0dce2278ec682ff187c0bf436f88662f521b4c0811f9d0d362aa8ffe859f10f4167432b886a31fa089c03f02250c9e07c8562861f016c47841b58c5206d20d1c44d034504fe21c813e81e318e407843078da21292181c06309950bfe2198f7285fb131c7fe42c98c2e261a163c45725a90abe3b586c105d21bfc39f427f8392269a13ac43103bd067e31d819e80a31abc028404f86e6013a136c61d1fc909861408674841b072421f88570e5e1c7c2fd855b0d2107ce22b82be839f078483880ca823b44240f0809f023906d62288860836310e4094c1290fe60e1a0d4c24b2491068e3128904833f118407581f28333202c1df419782da4e6a0c5d11310c6217c2f1839b04c5060e44d915a82ff168c897417788b623820b7c4470e7a0c8c3c6414d8c7a1194437414382b611741dd413f8fd22142082c43308ae2f52081c74f01a1040621a89cb070903c63ad880710d50366404886a81671cd48d540ab8eaa1a42045c6f50f7501de40392d680eb119431e80d110de1d2496b407380d24c9a028c04905a608f2027c0f50f9100be30984eb021d00b60e681cf005d00ae0fa81fd1675000e2a19256800300ac1068001000601d403b802d001a06c40008003005a35540458d5b00d6352c2c4806d1a9e1b242f985f70b2e013c6a880770bda355c25982fd020a26cc6b1897b12f2359c48c89c90da2132c4d882e11aa6129440d865b1ad2359432289f319da34dc37c8d5e805b022c00080031ab601d40e5923b05c200ac6ab802d1a9e35542598102805b067c015c08b0002000c6ad807500ee072428381b1019a00ac02380491aaa) (ReplayFast.packedGroup 6 0xd9c8424cf38ace4d0a4bbc01912ed22ae21788aa99e3159c8784cef885a32fc23f4ce9a40a19a2672c4ad1fed11d62198850859b403c23a82cc98ff22541364a5f913a214a52dc35314bd27762198a5a8a9315248e242d5867a10bc16a486d912e3e022efc7e91981155e2ef860318fe17fc59b855719ca2cc46748b3f10f61f9c7878b290dd22cf44ee886d0c0617fc59b8ce516621fcc59683c9079e2cbc58388c3156921b63018c7f0bfe2cdc3748b3d0c0633945988c7f0bfe2cdc3f38f0f1652108c6748b3f088e21ec2ef832508e6256c889837310d933b6192847299d3180c50e8a1f18fe232e43f88ca99cb180c2ff8c118e3e2cda572c433113616b24eec71106ea21b659587e1a2c22ad2397c3c908e51c7e44b8ae48ba3118c43645578ba2155a374c7290bfb224c49345d18a62180c2ff8b3718fe17f43948b3d0a722ccc2e886e909b517f62988c7f0bfa247a2abc6030a6217fc59b8c7f0bfa155c599853913ba2cf22abca1d143e247c397871f0d221f842ab85d10aed13b638f84ec8eb3211c14a922906e5191621f86448e8b0f743a2457f87fa15fa1d4c617075116ee21e8c1082ab0f940aa43f187e216ea29dc431114d046608c853a8cb71d6432d420d8c3a08324b8c44d12e115ce21b84cd0ae60e2a536c44d19f929666728a6d04062962672c1f903fa295a408c8110b29337e0b1930499af18fc66b4cd98b5216bc57941e9842e07a266bc21f151208145364cd38c42188c30f8cb299a318843118b58999f119c20f4ccd8c66165a2fac5ef0be9332e00b800d018d330e2578e8e8fc71f8c66e85a319bd1f8e2d785a919d10a6e348829b0fc531ce6398eb4998310e442b4cbf8826102c1c24cbd803e00440654c939436081c51b4c858c3a215a640c42d242100ae31f802a98ff180c3008b3498fb080c50f439b83960e6a63dca3f0a6628ea63bc4c90962429263ac4c918e712bc7504c6f8c6605e262ec6010bfe2f5a62dc61d07a9127e34c849e805700ac5848c5984062c92015c02b03f22c1a623cb5903fa2c8a601cbbd040a2cca0e1cb61040a2c9a06ac1c301aa070c6018203188d070e10381c281ab07f406a4c57824a045c2954c53a08a2cc41018b14957705742e58596956b3fc410281ff164925f64be8b60883744fc20d841e94032d840ff8b40939740841ca8f8c938f412481282e72115268e4d181fd040e2d2a4d1cb0903fe2c522fac5f50a5d25f64be8b5c8777005c1dd497d863e2d6a470c46511c12476783891d06e5255e30a86392352213c42a87e108161d6c43849278c2a272a1b0c4450c520d82465c0f10c72232c38f91a886c321e4423832508420a541b98a07141e265456088c112fa0d8423948cb816a2804205886e916309b476c8f048e1b17548b181c08ccb2dac3868639235a1d6c3aa915f17da2e545d3845910de2ad45258a49167619942148b81052a0c84219813b0c3218545ed8be101621c4c465860490cb0fe417f470d87f2120c1fc8bef138e2d5431481c7067a2e0419b8b95052a113c5f6873d174e109c423831d08661c345db8353080e255c458826317ce283c493893310ca0bcc3fa839714e22f844d1826d1f5e1f4c55d49a3967600ac0868b1f06da17344d1470d88661c324e3c3f9138d310e1a98ac0874b107c1d2831095431a9c356883c869b185c1a646fd88621bf212ecaa104ba1a420a1c0650286024261bc6eb10850ed61da841e956b10c422c8ab4986b334c66683c919b11afe11486be9867185c2bc4c1b88ca072421f913f0c891f3605f811f03b50ed61da87cc835706ac8da4c13803e0064076425d84ba008c0764c118e622fce3f2885091c3072c89f88e08f9b03e43e6422d87e208b404382888f9b1f341ae422f810e08bc146440388060d8410546e188521b825eac3fd037d178e7d781150bc6404a47fd16106951b8630388fe87ef0fdc3704baf8c2a15da5c6c42716c70d4c10549e981a6404a4e1c61b023e27a20aac15513852c0e4b081a2880f0a542034b01859e091a12dc45704b52b9e649847e94e7114c5394a758866114c53a4ae5886629c2571c42106d927a606081dc83530d640d445e3a0e21282109c21313d2090a176d113108e178c1764ae1940641c40e7923720312b7e48286d482b314ac0ac80289597042c7f14ac1852a109c45842478862091a55ec3432459135626a8c2483530f9c0d44abb81fe0db212ac6eb010209541464ab9801e007c09b4ab79f5e41c409b420f9e0a09b421f81c908ae229c5018faf09020f7c0278337067a083a55ac3f908fd09fe31d81c9227e186c13f84eb22721a32059c43d01651ad621e86b4956710f420f4aa9835a46d2147c3fd0dea0a3a553c87f14e12a86010801b01d91996217866487430f2c1d049c9885e0cf44e44901889224024e4c4591116272254cc7cf0aba0d7254ac35b07792a468c18288951b0cf41fc8c828f7f1efc28f87ba95171f9c7874a83842a085c1454a818b9a20444214a75912e29ce1f1847c94e318547844a6f88ae334205ec1cb0c76186427585fb226a1cd42ac80bd22991dd645089c88187010406440bd818602f40b2877494cf115c8a24a61867a115c217922494bf05144de4a4d8e52213a508c7f91349280603b89e58c3227924d0c7e7134127f639c831a93eb0344182919e93e7)) (q (ReplayFast.packedGroup 6 0x1a74258915691ab010427248cd8ce619f439b44d78d4600fc66d84d68fdf18c432f47c18a0e42c210fc5d50af9082610f82088b6b183c2da4781855a31223bec6f309b51c5e419847e8def216c3b48b0481af1dcc06b42358d9608d21a3c02b068e2c7a377c9a3163e2f140fd8b548dc7314c58f8bc504022cea366c7a70df51a4e55a8b55178a07dc59d466b901a1652109c2e70dfe084a333c6c9061e16de88f80528b6b10cc52f454180d209cc049404580d2011413480928a1f24b419744fb90f63b5a27cc43103b5135e2b386a10fb51246217834109010bf621c860f1db90b7e22c87ee848718c422b91b4829f13ac8be410194022daa03cc823103a040403c82df04ee3414820411382260bf47554079903a208c40b807902021bd424884d709521b3426384ad03123aac8608281050a1a842b3814f062a00fc1b388db12062424485911d13aa45c490191770fb61264337866b0f8213d41878f250a9e147c31f90bf05ce1d041218859071e204c2c181a10b6d135e87b90cf09ae044c85744d785020a14808906d007e236c481911d215e1b24031830f11d6135a248c531031100de01b82ab0af6124446a86671216160226bcf2b0967147c87a4491861e15ec46989128313062485184bf215d0c5683684ad20b10b7e411881d05bd040640e882302020b7e08982df05fb131c85742df903a3aaa089c4ad09623afa080c2f70d9a12a437d876500f2209440b8823103a044c0c487a70f36052c256906d21ea11ac83690f121ee0b7c0a78101055a0d9c4558cf9196d0b7e72582610a1e0a8c820826580c60b9c47591ed065104060a782ad06ce32e40808cc68313062425590ce831312cc349414f99ca4042089c2f70d9a208c40e811309521bec85784bf0d26052c3cd814f20b201940348f25062a40c41728b5c82270bdc36684a90df6205c411881d215e430477586a1097e159c01c869302961e9c3cd9059217642fc4df84fd19ee274203dc065012101e640e88251046423440b909700f63a7417e896f119a00cc371807900ae41fa03dc6e3103a205c4128823211a339c84b82f70d9a044c826807b210a052e26b814a80f70a14350818920fe16247cc8fc9204e09944b9915909224a4494484f9007e3d64849807b1fcd0996801907e831341fc0c486470b690626350899b133245648eb84912522062427c84fb007e409c8498ee305be3f9a089c825103a208c8468541210a191c08941898d92481a089c81d102e2094411908d19ce425c35086e30a8242140898ee309f64e0c2484113903a20942a090850dc6205c84b8823211a0104089909304ca3f9c01f929112ca062413b86ee8313425c1328fe7007e4a444b281890ddf409c5fe907e83133f247cc8647031233ca132c28104c9044e40e88250a8242143718817212e1a84411908d19ce1e0427c849112d225ac4e792030dde1c5c33787db06be044c7f38281134d044e40e8817104a208c8468ce70dc6044c377c2a3055a09847f345418dc6209440b881d212e1a8417b86cd09ae1bbc37d87a70f36424c84a86f10a823b8a378c4fd007245544df45418082150483f8f1d22d61bdc15746ef8dc6207440b88251046423467382811fce044c15182ad0556424c771850704da0332371c825103a208c355908c82970a140a546ab895a41fa1a7c4ad20e90bde37686f11a1a0bdc1a7881d0b751a4e25690a285ef0bdc65d86a70d56209440b8693095a41ec7f78cdd216d1a4e17b8cbb0d56209440b881d0d263394256907f19ba4302349c2f71976338c3558825102e208c3bf8cd5095a3f1c66e90548cd3340482d42f785ee207441186ed0d4e1bc46868ce3214e42bc3bf877d20a10bde40e88230d561bb435386f11a1a338c17b8cbb0d9a205c41286930dde3384481911d120e273c484917f24061df467586e319f619a468a4cfba11a1dfc66a46e3a1ee1dfc834466986ce1b8c33487d7091619bc38c82a305663b7c7828cfa8dc70d9c01f877f013205ec29083d9071e0c8c3718303208133ae80490f1211243b4833836708da0f640bd809899c320744118817104a1aac3538ce3197633846758d19a01242248768d17807e236a675cceb1a2b3f2c3bf901099d700fc02982ad19aa236c8344ce1903a1bb43788d0d0efb16ec1a742f7903a208c3538ce31976338467582f71a2a130c3be8ebe9a2b3ab4678c4b1213133ae75b84b1214d0bde40e8823104a338c65d8ce119d6343437886ab0d26205c6788ebb1d0a3afc1b3803f0efe089417b8e8c99e32074411882519c632ec6708ceb1a1a1bc43558693102e12c401990af1fd642ac3bf836711b6414417bc9071212273c90186690fae122c33782f70e3133ae7498ce9896241da670ccbb0d56209440b84c7095a3a9c67f8d0319bb00fc2b3836719d2236a17bc2a305ed336e902822499ab412425690469977343437886ef19aa338c37886a70dde205c411881d124e16ec4f2884f19ba32ec66d860f0e26338443e8cf099c71bc435386ed0dde20746714ce78ace425a671c92713ca338c675848b19cd344e43d8d189a1b1a9c40b881d08e9341625690309a0712b47474d018efe433a67fc4ad1d0133f64538483085e0d225e9cbd30a662f72678ccf1220133ee665814e99f310b465f847c99ef45dc24c4bcb8a722f2a67ac00521be) (q (ReplayFast.packedGroup 6 0x1f0c06b902b04d600c47f540d7a1561f0c36389bb12223d7490f80d706be1f5a06bc027002a122406b8136806705ec003836b02262074414849d091e0dfc523801d002a00cc25890ad21561f0c0188feb028240ac02a89eb0d8d00c601888db0d460d9c2f24113893a123c09980070952291c04d89df004e007424384890226126c26b843313f611fc0ce854f08ae13a430c81bf18de17ea274ca6b10ee29a226bc0070952291c04d89df09d2153a24dc1130266001c2548a470136277c2bb887d0aca2b5c5fe8fdf09ae126c31e80612269126e013801d02f22a240a4849a8aef044c24e848f08de2b6a24ec133000e0dac41b83f9022612742b28adb10f62c122b2c87d0ac9135e564887d159d1276003836b106e0ff41fc8831104a04cc0a6826d01a9126e1bf800709623e72247c37f19d2001a1bfc00706d6277c1bf8079196e06542d2437f800e12a41bf8a470136277c52585af090e12242a781950c324c442d9437f800e0dac4ef81950dea2a6c2d78a9e86d7131c63b40078136001c1b587b106fe31ca1e8c69d07a10dae0038765013619e400a836b18e61e9c3da879b0dea04fc75b8e8d1d7208ec34e86ff1d0a0f4601f82ad0e2a274c45c878086d7065408980070136277c33c8015091216941bf87a70f6a1bd41b5813f047620c440b8cff1a0616542f388551f0210f42568ea51d160ab4543437f895a2d721b5c9df032a1694003809b09121e9c37a813f109e11d42f38595102220946818c350b5e2a6a0cac7e709ad035e2bb86170261026e4b789a6800f035c63a8eb5000e20c474988290226205c4d3899b13be1f9c3f481330136065489a861d06d60b7c0a68cd686d716cc2458a62832b035c4d389df133631d475a80071052205c08988311d261f9c3f4813301363af431c851b0b663ae4245885b15e1026e33c8027002a121c2448619016617ec11e8e85013604dc7378365158a21dc31c8ac6813719e400a80b3047a3a140bd81951cde0d9401e8ac5121221f404d4195804e00544ff81388267277c52540d7800e277c25684c51d46205c3f38cb70b49001e4ef80070b06035c26b85a481af001c06b813306d625a463a8eb51336277c24384890c3206542fd81130c7216ca1b5c13301ae12a433c868118ea3ad437d800713be1a1c26b8af715ea0654089836b10fa16cc39b89c915a9065640e887f1d7a1fe457c413381ae04cc26b8acc8267035c63a8eb513be04cc03c880b09ae16ca099c6790d0212a463a8eb50df60f9c74980d71d761a840038ea1093a126c75e87c3026621643fe89f113f2487c48c87db00fe0d9c744826b1d0904ce75080071d7a3aec3e180d70d42126c4d3899b026625a45098af715f2121c24486190faa17ec4f3851b136e1cec75c41338952269c4ef854e81af12a44d389df0a9e065475d856d1cde123c2b084a90cf21a0463a8eb50df6269c4cd80070b06277c0138015090e1a2c24483d1022604cc09c81370c3605ec1fe85fb1d2620fc28d88131d720e3c2908e8504f63a3461c80d682671a0434583f31d2620fc409838f06aa04cc13d837f1d1a29cc2368adb15b2159643b8adc82673a4c75d8027002a3a141c28521086e05ec09943d1832a3aec2b68e6f091e158425486790d0231d475a86fb0d42001c750849d133620dc40e896b1d7a1f0c2b2835f07a21b1474243d1803a005413d81411d1a3a241cb807f122a45fc23583d08d8b236c2f2c90924061f5a2b2c679004e005409c813702f6443411e8e8506ce14843fc8ac6832b065443f8112832b3aec2b68e6f0ac212a44d389df10ea009c00a826d02720df4030c6190a9d001e0ca899b1d76135c0308af309162bac00384e98c72186489a40078aca122c4ef8afb0bfe2bf450a8c751d6a1a844d385311d4235646ae8aff0c4221dc03c91b31d7a26ac4d786c50f86179445e80070e061c043c540079372254c4b984e9000e129a030c48924c2277c0ca8c751d6a135c030881d00f220245258c0b160a21ec5764c0b90fa2bb656b8433158718644294061891218cc2ca806100f216cc2458aed14c72bbc43b8af08b672bdc57a887715f10dae75d8679004e0054136813f10a204e47fd8e6f1d0a15b41b58ac289af12245d7419593be12240ca8baf0b4906562568ea709122ebc33c8681095212b42628ea30df6159c4ef8af715ea16cc53183fd19be3a3c56684d715aa065460544d7895a1314751887d079201e475487c3072e135c743826b19fd065625684c51d4625bc2548681032a337467f45a599b22bec2d28af4996f12249304c0b8c661224983859495af2b6c56b887715ba2ff631a8060805f2bf40178af6869b122456c8a5d0b5216bc3248ad715aa01e492f834d19ad297e00a80231816184406449df93be12b452f4b5d898a3a8a52fc9df12de297c6aa89d094bf131c4efc99b134e27463298c26934f269c75084ab1d59269e2618cf09337291c6ad48118912204232bc60d202d0f1631683c48ca7121c24486530cae17ea4ccd11f11b5260e03182e713be23aa4b7c4c712dd1e8626487a092df12fc2568e9e92d7340c6618e93106a3a52030c48900c125a6309898292cb1be404684e0925b10b4240469f8c9e195489a40ad8eca0a8c27a892d0d3e259497390a9096202b24b2c0310546274c45c8c48925b402c7f586ff0066) (ReplayFast.packedGroup 6 0xcc07780c3006e02b400384a90d02009c00e80150d163c9c870805d0d3a00e4832828304f201cc8439007207200fc364809d1892240c88e91d70b7a451c03f84a71f4e0e3c873858302f2467c409409d8d9200fc108869d00ba0054243848900460a8c1598ef7019614142fd851b21c61bfc17783031222244c48b890d137227644bc88db0e7e1d0425390e50ed21fdc874881521cd00e606190e100663c9c04e8ef7056200e204ec0c321c212a40778a510ed61dfc87190e90a36194c89a85050a9d00e618e803700ba438400384a91dee00e427e809d0af628ac46782db11b2011406d82e5207100ce0a080330a3e438a019c1410186438434e8033000e03bc05684a90dfe0b9c3b5876920ca43a413c8653200e153c28e84f5226a141477b82b30446241c4e7871885cf00cc52842d38c6217ea148c76714a100ce2a380328457438437f825f0e7e40e44eb82690a5a015497340338eca0054254801d000e02440618037015a1a04019879f0f6e12bc83290e321c21b0437f825f207209cc134900700aa014c481890713aa273c39f89bf05c23bdc115923a84bf1b044c1422b91860a42019c0c3015a001c12f822b05a609e401b84af1dee401c87082b300650b4e06187be845702b4061822a84bf001c93a822b867e1efa061c037015a001c254801d002a008c38881130456141c0488133046a032c06187650f5e1e543d582a305a610ec12f82e7095e419487482fb226a185c1fb847115a6122c56a42fb8bce4422173c0070046030c243848903b2253a12fc037015a001c257906521c643a48038f2700a60ba43338907207224bc139832908da421a115c4870456140c24480ad0e22044c0a085fb0c5a18cc28e863b04be0b9c4718a2285cf3bdc00a84a9003a001c04881a51ed207740e98a1e84bf0054254801d000e02440568027050a0a041438a0304be05e453a869284bf280c0ca8027002a06f409c84390fd232fc23d8692845702b43888113006e001c2548015026608d43b287af0f2a1eac0a090651dee438c874822b210e11b401b86c10eca0054254801d000e0244056872b04be0aac80380452072018c173927e84bf3e0c552422b84fa150480390390556018c1154141895e00da099c7a70469044e00380ef050a000202dca590d7100de00380ad006e40ac137905104d23fac13b90a50982426402d8907139e044c3528e270952050409990a7055a2abc16d825f04d7153c3298a5e84bf389c243848909ea1414973826b0bf504ce2548007015a00dc815826f20a209dc85284c12132044c0a082691fd6389c0998aaf0e6a08d64e8854e82671a1c33c82a305561cdc2838ee480b71a9401f80150046016a089c007015a00dc8158277214a130484c82691fd61a9401f826f20a20054011811300b70eac4d487811dca0a8c02d4113802a12a400e8007015a00dc815827320ee09bc828826904ee1d94048817b0d02241c484892f22fe11ac1eb838f05220b841964037815a001c254801d002a00dc83b83fd012100de01b876502263fac35280ad000e12a400e8015012204cc8288285214a130435e823521321edc8574133878e3fac11f831d05160c741e386a5007e04cc857846d01ad04ce3b287990f4a42a485382e7055a0bec3c04037815a001c01b9099098242941439077050a414425481131fd6007400a809102f604cc857878914a108d60bd846f0dba0b444e08f5d223a069427b8f9c80b7032c28390a6806f2944056800700b642941439077050a41440898feb0952007400a809102f604cc857877f0ee6429c854851f1e3e00dc613854e806f13d428380371dc904ce01f8829103a42ac85683970a41016e71384a900b6147c85487670eda429c85786530a9e1474099405b802a12a400e8007046a414404880ad050641dc0898feb007e389c243848900463c7c12f805b122224344d4803d05463d7447b80cb03b2141c2fd90a70ece09ae28d90a880b7016c0bd86bd02263fac00386870d0213dc122807f1f3a0b8417790ad034a42a47ae876305a2219c23790ae84bf3c7c02d801d0d7a044c7f586870d02009c12f891109ee0914985807f1f3a0b84177838f215a42a43b1919f10d2219c18c817884bf3b94352803f0d0e19e4013801522b224344d48225044600f4151835f214e3d7439b8a0309ea04e42b08498846b12a40a04113822602b40038281214a130484c827920a212a452881419c4e1dc43c2877b215242bc85386530a9e146c099c5032269044e056800705024294260909904f209f4254801d002a02440bd8765214a1af434c905120ee19e400a846b022608f41af924082271d9483b9051214a11ac35e82a3022642bc3cf87ab2152429c17386ff065223c44954113a0ee4144235887501af120c51b40ad802a00742548093000d026e255905a80ab401c15690e0806713f45554031895612bc862400789521a0433c809b000e291c1b5837f00621bec11a86cd0f6a00cc08980d709621ed4340801d002a008c8538055055a27b412f8a9312aa26cc16d80ad08760322089c09b000e0dac25486790d0200c437d87b10d9a005409f823a8063001c1b586f50061015681590a72152015415685b711d5035e1bf800709623faa019c37f000e12c48284031800e0dac089881d10521274247837f006612c485690ab0d42)))) (q (q (ReplayFast.packedGroup 6 0x12a400e8015078e00f4484890b22fe45dc03c849901360a2c049409b89ea002426280ef0066001c254801d002a008c049809b216213f477380cb067e09aa04dc03309521ebc11a407982f613142b483d71ebe0e540d28f9e807b00fc3528009098a03bc013801500a600f411282a31ebe0d7c03c8a03032a04e203cc033002a008c06580c703ae141c8d58653013500ce0048033095a131425f909a806700c400480070952007400a84ad097e02b41408287050a49bc1a7803f012205ec03c88db213e20a40194079802a12a400e8007001200c425684bf015a0a049378091050e0d3c13b9029121245fc0bd83d707b20e541b28f9b034a3d6a019c66309060d32018c033001212fc26284ad0062001c254807901de426c32987b70a9e026e00481950c3201fe45b85a480f31a0433c89cc8067002425684c5097e11a400384a9003a005406e809300f200cc84d828720e900ce00a84a9003a001c0488093001200c403f83fd006501fe254807f001101e62348031001212b426284bf01ba12a403c846b20a601fe3d886530a9e20a440e8cb712d2169203cc46b209d01760038287015900c600384a9003a00540498009000e00c4141828700ba12b4262847120a500c6004800700621aac2358315050a017625684c52169015650f81f7144500e631880378c22197a018c0310012001c340867908de00cc0a584ad08e2411a019c4ad098a41e2018c009000e062425684c5097e426c0188285050e413c23690748063002426284ad097e426c0c4803108de41d2018c015003a001c25480090ad627bc41888250b3615f433185a4801300dc00480ad000e00c41438033050249bc142809b04ee12ac01f903300c600e4863805500ba11b40c480791052433404e90ca80bb09dc819803f0d4a0a1c1428027002a017403f8321060606544888915121a45fc01e88db044a3d8c865835f102e04dc866817b072e0f5a03fc6c900c6014c481911d11d6091403f90c905c2433418380d680bb1b2403186870d022b6c02e805304ca2abc48190c913924474120876280bb1a1c33c82a305561cdc7768509112e10cc53a8853159e205c1cb90cc80ab00dc00480ad0dea00c201cc0370012001c056803104ee12ac8198063050e00cc140926f050a026c156822b1206447403f90cd08d61bd4388881d0cd2036a019c4ab2101002601b80ad000e030c019828104ee0a1c02e8009204a42247ee822b00aa018c4818f1b223a23ac111400980ba00e4056800700660a1c1408285018600dc1088009201240443bf846d02821e6c60f900a8283120c56d4009806e0844031805d0072030c00490f1045601544818f2b223a23ac259400980ba00e4056800700660a1c1408285018611b400482ad0efe1bd406dcadb11562aba004c05d08da00dc10880630282001c01980c30952007400a8817001201fc1cb80db1229084602e8039000e02b40198277018640ec820877f08da0a1c14284830dea2b6a0a0c05d007202b40038033050e09dc14080c3028240947dc903b207a410434e836704261dfc48483d1240619bc3eb414180ba00e4056800700660a1c13b8285018600dc03186c904be244418781410421097e1438281121a084c808825f055d084e109822b05990abe8048fdd0efe11b423a8ada84bf24343b2879b04be0abc60f9008855f243410982af059b345c84442af921a084c351852d055a1bfc38a425fa01608ac8754141806e1b24056805d061e018c475800700660a1c03c81411e36088e28f908a828300dc36480ad00ba0c3c03188eb000e00cc14080c30952007400a846d136202440a08f110a3e402a0a0c17b02820f644a4890d1a2e084e11590ec82830d941b38f6b034a3ea202ec039015a001c019828704ee0a0414280c3006e41247e5902120da018c02e8903223a01fc835848308de205c8348367027e2afa02ec0ad000e00cc14282811f96030c833803900a6088c1518edf1e0a23da01cc0ad000e00cc143827705020a1401b8829103a00e48248fcb204241a4835803f00c6027201cc0ad000e00cc1428277050e207401b80c3050220a401c86c900ba018c1088911121a050434e822b1e223f74806900f0f860e5c28f8213201508ae1568052842323ac122821100fe271c28f8f1a842343cc28f8f2882834024004908921da00fc04ec99900fd017601b80ad0186001c019828104ee0a1c414881d00721b241878911121a346401b80ad0186001c019828104ee0a1c414881d0072015401b80ad0186001c019828104ee0a1c414881d00721b241878915130a45fc0698027003a3f74806900f072e0b343e187ff0b0611ac02e8d0e80ab0ab43334039a04a3ee481d903d207e1a9401f878106ce1f0c2f24033818600dc0568007006600e43b281411e4e438434e80550f3e1edc87190650d821bfc17482af04be08ac4eb9039091a24341348781200d01560a080c300721d940198f2721d2084481c90e101de00dc05680070952007400a809102f60154832828304f21e8c19f8339210e401c87182ef013a2a8a02ac6c921d21d9433c8015061e24548bf82e70546015411e827d06be24c484342e78d920c3c489892f05ca199c194900708da09f48434211815a001c139826f04d2421c832900708da0154287805281b702448bf805d82f60f5a01cc037095e) (ReplayFast.packedGroup 6 0x8fa098c42f1326124202dc0010f461e543cf805b026230e4782824114f504c600087950f3e3c141028a1e80b700043ca879f00b63c14132405b851e00043d187950f3e3c14493813100b6295c53f8a7714f616c40858a7508ea3db453c883307963d6202dc0010f3e1e54782863f0a36147c101805b14b90a3e000875300021e7c17487951e0a1e8c2a5851b0a3e314c78280ed06520a3c809831486532b4443d8ae8851f00743409169000e289c14781ad03da0c52182ca3710f62952174c0010f461e543cf851f09063e042f3863f03320fec02d405d8002151c02e8000807b00f475542d3885e29ba06ec863088e113c3a98ab0807b12bc761400180020ba406e803c8483081451b40dd8c5e183c169404595ee2a1453488a902123b3201eca4b00aa0006528873905d21a1c340876301ba00f41b58a55144618a40008a4b10ee0114506898f015a176c2ea82cd147646cc5214001890e18b430686570a4e1c441828001226900f634086870ec600f42f3862d1496148c2f980dd06d6009c3458023065210fc7d781cf052e090422a833320020e9420f837706b909060818a4a807b1a04343876301ba121c29380d7060a00f489a860f0652292a06ec6810d0e1d8c17486790a36090432c86550a8a44d4208885500fa251c06e42418a361a04343876305d24584525831505b6176c120854e86d7121c31d80eb0a4d0d3e3108f77133e01e2081c103146d0ba6343868105d21d8c8b080091496040c16d8981146d0276199809c869b225c4fb432f890e23dc30c850c865b0c5452543298d0e1a043b1916106290b9e1738a50862b287c0fc8a22860710c423d42e98012015452542e78a6e28fa170c46505cd0156170846500aa0b9e43f831880ab0b8436782e108ca18f402a8027003a12e2170c05505b7288c056c1fd14350156056810300aa0a2c51b40ad815a001c16d813914750b6e43f80ed0d1e0b6c51b82050c8a287a16dc3fb090627d467e42d390fe44d420b841112c621ba145c45905150ab654781f91509082622c836e815b176c076863f0c720ab4169854f0482015642c863f00aa082444580ad14450b4e31c801d090e008c8ef8524855b176c8cf82d30a3e0ab407682cd0c721194554826b14750b4e068881f07610b36528853914750abe5e98537179509ae13584af1d5d0ab641a882302990a2e4458f84815b07e451b83fb015903b644380ec84d71e8484d40ed8c7203b2081c1ff144503b63a8801d090e008c3a7852f020603b2132c207040a295a12fc465063109163948f048483072430d9134847f180c3008a7c8333226c782872b15ca187421f8198846b1fa444b826c845709b43d68856844b18ec06b42238e563f5210ec7291fa9084e24485cd005f18dc01741a58c3a10fc78285ad0349084621e872b10a1075e21e8c0880bb186402e41a58e56073a0ccc023039d04e62ed89648263009c00a8489027204c43f386151389065644d81898e563e020a8c4570fb1016e462805a829720c42be414188ca0afa099c7e908720e1a089c35508be0662077c24b1f66208c14640db8c6e2aea06bc1c90c3a44d2063c4fd1de9030e22b8f46815b287c37e8a548137117c3a2407f8c4213ea03cd1a30c9901762438fbc8013001c02e8009024101ce3068545238901763078548808b288c7bb8a548013183c2438489001100f600e8015244200d2019c51f0cc500260e582d2800f002425680068063115c0a8402f82ba165a003c03300620024003802f0a8a026c56c4007800e00be33c803d0d0212a4019802f0d9a1c440898132800f01cc2178679007a1a042548033005e1b34003828100ba052c283804480e719e401e8681095200cc01787a70d9a1c44089805d000e052c00486870e6e140c0ca807e805f01e403980ad007a001c0198009005e1d9433c86810952001c019814b003a00542438091199245342a7402f8cf21a040a584a9003a005404980910dea007401a84a90d0e1a0433c868b1992153c20e85a90b5e00ba056c033007a017433c80070d02052c01880090952007400a80230196031c0488505015a072413a807f8906194c03f4073806600f402e8679000e1a040a580c300e610bc4ce4073802a001c01e84a9006619e4340814b01860b6c00e8091006201cc056c0ad0a8a2b62061c03d000e12a400e80150502024a056c0310012026e2d7819515a900f600384a9003a005401e8090808b11ec20a82d6807b0024262803d1fda00242628031000e12a433c801d002a024c0228279013608f451b9053205a005400e8093085a299c4f0801d004603b479082e5145d026e00484c520a640b400a801d0952001c049803300f210bc533809b1e420b94517809d88aa478204dc01d004603b428f845513c501e60188a3680e700c400a848900462b4c064848b15aa048c619403d806228dc00484c5000e12a403c9079007a40b400a803300e6414c01f86a501de008c04d809d05460ab43e080ca813b12a400a8073003a024c01f86a50046014c48591770906194c04e8aad019616bc27a8498813b1a0400e900105aa45a204dc007095200540399053003a024c10e80ef006600c477382ab0b02241c469892f14560cbc217876505ae299c11a8fe909ea15ec7904079800e12a400e801526d500f611f803f0d4a08740048031000e)) (q (ReplayFast.packedGroup 6 0xde6317889108b221ba1bbc63510d50dc63088f7486d71d6c3aa8138869f0e641ca9022865f3e3c1cb8f88810702240418028865b214c2f385ed10de44fc03b4001813e011c0004329a22a102c0f0423b8cfa0f741aa867f0ce608ea18ac60f0c6210fc884884b20e24b548da809f000104ee21e86b50b762154390813880b31b4442a87050275002e2198058800300040054313800215ca14dc00105350c160008c5685cf000438642db8002106a16ac00109990b3600088ca856700044ab4165800205920acc00102b10ac6000855a855b00043f640b5800202d2148c0010bc505a60008168851f00041d7427180020dea055c001015509a6000867484cf000434a426580021442130c0010a550976000866c8483000425040978002025a03ac00100e90476000811c80ef000403b423f80021c7211dc00107250836000820c847300041bc422580020e020f4c001203906de0009162835f0004848419980021fc20c6c001243904ee000813a827300043484029800200a206cc63501b1040e8938bbc81b7024402181e281af010c033894c818b03dc89c840b221102b600090712039023e20c840f070500d67988e6902fa39ea016c0010d5e06da004c001005a00d2002c01124cd00060008a4b001200141128102801300140008a4b0482287a000c0db0002023c5258009015a072434f83c4815b001451b8a1b0402287a047c0051925016e29c807906e50156317886a802b06bc4534005800a18ec002805b1496035c00a40278c7a037200ac1050651001602d8a4b062a005400284870c36031439a8512802b288c02a8a51000a016c52580010d0e1a0433c84870d160b9c51f8601004e02b48b2801502720974517852f1f9a18e452a88770e7a0d3a013c05b0659008e44b8b00803b18841b94015800a10bc0008681002a1154199829713c2023c1894015800a1a04013801d002a008c8b482d503d104e622a833313c504c622b849081db0d0461c4055800a0d04450922d000a0d044508679002a120c1f7823b0e5604c2002c05b14960154002832881bb22148d640cf912e04fa063c33706050176193841e80af2b9c241405580aa001600280150046280c30e80cb0a0e21b202ac05b051e292a003c44f0eb1001602a8005000e01161b783fb112e04e47a14005800a016c525800126320b6a003c007000a0004022400780ae001c02a800500b6292c19782cd0c3610c4133826a80af001c002801d065e309446b405595ca0012022d3190241001602d8a4b008a31ec022801d002a015406e909d000a024c076400587f2015406e818d000a00fc352909d00ba011400a8023018e09dc1388eb120be12c402b84091de2033c218847b08ae0482063c05501ba063400286a50002436484e805d206a018c0cc828520be23ac488890d0b02031c778419980aa037484e804501d9063602a80dd213a0174022826101db3ac42588a3a81bb011402e86870cf21cdc0c687a501ba001c41d848281bb1bd454b405d808a1a1c33c801d002a017439b80dd0686024c1358a9680bb0154022909d21a212bc51d40558e220004917886c808b1a1c33c8015004612a4076823f0e6e015426f8045000a08e413482790196017413282911dde066482e426580023bcc83082b104c90176000909d21b2434481a849f20bd011602a86870cf208fc39b80ed0002005401188971e0a0174067804521b24344778876d15de2abc0588a84808b225c3438679047e1cdc7c08615002a008c78280cf01da017402a805b14960c143bb8aaf05660ab40828044860b000486983050ed22aba182c01500460acc0658eee84cb000400a8023155613f40658ef2818f49d4294405580b6292c076823f04ca1be402a84dd04c2001434386790e6e000424488970e3e21b423a805d0bce205c2d98595153a168c86390c90dee433202ec01500463c1486e80cf018e017477a42e988aa4542150c71306e9099641a823f0d0e19e439b882f08e908fe44d823e83331a7437840ed800214a424385250c76016c52586870d0219e434582e704ba0cec37980dd8002226c3de405d85662aaa02dc001090e002402d86510cb2149202dc0010012121c02d86550a7d016e00083c50b6a10cc004864f226a105c38b400180b6292c0008611039244d402d862d14950006000805b14960174452862680bb017451b40db8bb2002202ec05b1496002450f82010bb2286a02dc0010e7203b402e80dd00b606643108489147e0c1451b8601088e218c0818207040a283450d8a1f131e19342d0800714760ea406d899e833300040cc8265051f041418a426580ba000400a802305d2115c132828f0195099619486870002099417484570396009c00a802309f2454c30b81371126124429d82a106ed0ca663e8a1a85d300040cc831484cb1d4c00041838d6e2ada047c3e12001016e000805b062a0664081405b8002017463d805b0c76099451b8457236a023c0c1428f91421242132c2071436176c3be408f8002007400a879d0686137c26d81ad011d08fe00e80150efa1bcc26f8abd06e1084e09b81e281bb00040768a5480b700040768a5505d200043cf879500b603741098c9281bb3c1466b405b8c420ba402d805d00021e7c3ca823f051e14c406e864d146e081450f82c9133d037600087391356444c06e423f9e0a) (q (ReplayFast.packedGroup 6 0x6bc2e6880d0fd516de782882b090d16ce31b803108ae16965018faf000246d21c9c61d072516463c382608b0f15740b3811b272d15ee3fa887f02990e4e31c83928aef41c4295457388ae09a22b5c461048207aa161cfaf140641c405d852a829f15ac0a74189848e115c21881c91e0a083c580818905860d2420f80f5048115ae2ac826081bb18f406e45698c7203722b2c8331072214a2add2a514063ebc000919e8a93193c30893a9039246bc28b81808a83119413445258c1e1972186c88d1e5d031630886310b9e176463f8a031f5e41c444a82fd061a04dc29293750a32031229fca03197a060a16bc7d318fd03de16b84750bf6157c07b8fae8a5b0794090452b822a05621bfd19f11060dfc7d8416d86aa05b2292c6310c221982291c8950cc1147697a87468a2718dc61f451186aa0f743588225115d143e1aa83db0bf21b7c0144509852e10341ac82d9091201240144505899212c485a4503852e0cd411c808b0c9513f639588811e0913ee31985c10aaa165227cc54523e513de21f861d15c105de198817689db108c67640c5839203142fd436b88620daa274c43f18b5135e38888751e09037622c84330c3203720f0c43b03c11336209914280ab222402a44bf8bb21fba25cc6c3090d1276382897a88eb1ab420dc7070271004e009849c81bf004c06f438f80260e3a06ec01301b90e4e00983928823004c23a400180260002041c0130105016600980588277004c09d42d780260b5a016c013005908ee009823a870f004c1c340ad802602b2189c01306250a6e009829a860b004c18242e780260b9a16ac01305a90b3600982cc8567004c1594165802605920acc01302b10ac600982b0855b004c15640bd802602f205ac01301690a46009829082d3004c0b4428f80260a3a138c01304e102ae00980aa84d3004c13443ab8026106a132c01304c9098600982608483004c1204075802601d208ec013023901de0098076847f004c11f420d8026083211cc01304710896009822483d3004c0f441b7802606da0d7c013035d066600981988273004c09c4029802600a2155c2ab0a1d07de5df8b3503ee2d3a0eec1db03ba102c2f391b4862f186452640258b0e4162010c44f2231004e5128013062e0084012848d07560ff40c14013804210440098a3489671ecc3d48f0485eb0a5417a44a99fc2435c2648eb2894f175c2a4410b8b2217ea010ca25062e0d0c51a83170042042c4498a49040a069450e44a188c22aca24fc5550b8218cc335449d912e10cc05a449b8c32215a0d4c8952765037e07280df005205940d443b7876e0ecc20f4499997a2ada17dc2fb2369125e3428736870306b41c04491900a0d6c1df448f8c0e04342b7448d8fce3f62244c3352279121e21f8c84812b09cc04a447b802200340ba447582ca067a236c3f50265031e22a80c6818710b4061431589821e82177c3cb14b5007643b801c81932204064421984320c52089c3dd02250446177811088d71e3c24b42ed88920bb20c5c8470315106e0e5868c86c3071c1b04407884e101a05ec45d01790eee1dd86e487ff18944b8429b84e20a6a15ac3ff05690976341825c82530fd4094439586861dd2133c3e91501086e10d826680eb221c03a43938866116406ec885072a037218cc45911160c6218bc393146a0c5c208ca1d040a106a1c9c39314420c5c50e810b03f2292218bca4f08220c5c20dc10b14910c5e1c98a2108d611b410c8455145a11645298877003a281c39e8393144218a442381c7062e28cc220861d1fa228c41a98ac11452443451e8537083511b61c98a21063a3b44235c1fd14311046235810b082111ae0858a4f146a08642328a5310f211745198461145a3ebc07f8a03015210fc30e8a49003a281c49a846b0e22215c3e987e9083a28c2235c879003a281c4ca86211f7e05bc5148537221a28f220ec3c906a62b8a0c4c89b15ca10cc30e8189039d106e1e2878c845710fc30e822a8833171c0ae859a82170bf40854411944229240ff8a34806717640194409908e0a5439e818a87c3209c0a643d9854e098a1a7c61d03b90cbe1ec834f065e3e2a1a7c39d069e407a1ecd04b069e3e3a009ced1144a0fe400943d786a6001a1e8c8f90c090f16388886c874b21e44de43938396115c1d242178c1a0e4a10ac1931cc9006e230834a8027085c009801b042a2a4454142c78ff20b1a1d7c7d306d9042e72e85d7147239742ec80250b9e2adc2eb8013003602441d7813714320854518810b078a287451284b1033a08047a783f914690f167358e67095e39c441d882f1cd20d9c73a43af9cba173c52043ab8dea2a0a1d4c8951845086610d8219039210fc20f431783920c5a1d2c433227d0e860468732862f114c218913e858f0d4c1d040c98e36032443885e70be22154207870e8193102c20a88550bd61c3a016c45b052e0c5c0e4843b083e0d641ad802d017202fc0144017802e003406440038c66000a121c4570c621e3c12182c7039610cc532889d13ba11fc161805c853f0a7c2764399863e47621cbc62b1e010e5602c886e872718b42a28660871f18ec1c3d1150f1e0472063c3f9018d0e0639680110b390dde31d925686d7115c13f42d790121f7c1b58376805b0a5c188913d005a0b5a071c2970172038c7b8437f8a3e03421bdc3f50379) (ReplayFast.packedGroup 6 0x14dc03c40878a06298462980870a0514965c58bc9178e2f043108877003a14e48d191b2810f05742e683fd037e021c2e6840102ba144631b80e1115a0562281c1c303e613de5938203161509561fd8faf022a18748a9801304aa106a24bc04f0786121c33b849689cb00640068136897f1ce42fa42318c3a08c20c4d0710c3a4ea444b871f046a062455b80f326f912e631d87790755104644a8216880710f4538422b912610f439582110b761f7c28140c9845609b4243879309ed01de3a785b924b603c4064840b100201dc0cc8bf287b716ec03b43c581fe10721dfc0770ba10e6e246853e871f0c743dd40bf817e00a218dc6d9105212e2169cfaf023e0b4c50142fb8c721942118c2fb08c610fc0e488ef10fe08c41368f050fbe1f94466828f012e465c027835d197a0d3a118c43f10fe09b44f280b50fbe08c207bc43f154e03da17dc87f0b7604ec35a8231851e201c2e8422790fe18aa07dc7cb01f6157a0ddc43d08c2072414b918d01c603ac0cf8411076e02fc18d834f02d2012c0dd87e50e621aca08dc7310e4204e2047c3db044e0d541cd808f0dbe08c414c811b00510ac631e84650ca1054e230829708760db40a9856b04820ac4424911482a7054c08a82fa86f3115c4508f8486e310bc19e8a6686db10ec3e6430387f6400217bc73d00410b7e13485430112139216bc4eb1f6e18e45e785fa858310d40e5835502b611748098563060a1442117c3fb08ae133c445863d05be12dc67e80ab04d20bdc11742478dea20f20b8d33b02e1082e21785f881eb10ec1c740c589e61fea01cc45911163d1a00dc20b00362fac952919f00022ce41bf8be7007208145e14039841600e40828b1c8073006c5f5820b0406081c59c864b1785006e10580f500a2082c07a80151786006c01c8b1d04022ce444a82ce8037082c07a8051041600545e18039163a080459c80c50036086207acbe7048e03d41e28bc281eb0c0c1238be70416072c01c8b1d0406081c59c8bc31f5e280c30e907108ae0b0407a83aa848f2f9c105803905ae0c0c5e1820516723f445d2824707922ed4809829109d208741a5424786062f0c1028b391f5e03fc7e88ba516fe108c2238247041600e418e847312b62574889893500fe1fd41b687d3045623fa1b6c423041610741b68bb506a22da40ad845d07ca0efa181c10504150b5e1058be7163a081c5e182030c8a2ce2123c03910ee21ec5f48bc306862da2105cb53048e2f0c0ff8be70c1e3b4c105424796a600e416b824717ce07e47658b3885af2dfc219820b16a6071c01c831d112e0fec1b789f705fe110422a8bb517d62e4c1238847052a2f9c0fc8b391fa2280c7828ba501521c445c642479852082e5a981c700722c740fd81f503fa2f0c59c8be7116a10c405482d717d6211c228889d059e2dfc5328711113a00e418e82fd13ee2e945da8353084e082c5b48295048d0b5e4878611039218bc8d78379112225b41b885170a923cf42fd4247866e2e4a028c60f112a12fa01cc0391d06014201cc24717860c0c5d2842100a22c740fd8201079e2d4c59c82191f5e110422e846101fe2ed45c98039018a2fa4191847312ba24d416b841c818b18c406285248073091c5e181fb16a601441008b3910ea00e2181c2fd00a1091e0288247113a120c2da88331cb1091e0288b39002a2d4c0fa8cc9163901465f38051048e2f0c0ff820516a6156c59c40019f5e0004501424780a211641238b3908622912123c05117ce080c58e888b187101465f3805117260c0c5e181ff048d08fe11f8508860701445c98be708aa100c18183fb163a07f41234403967207e4123d16116a501465f382471786081c58e8205167207fc5a98beb10f6113c31088471f5e280c7e880ff174a10841e28b7f052a0c7c0288a0301522fac5f4891d0e260b0c5ec4051884202a47ea88931fb21c440288e0d1fae1f4c20143c5840e2c741028b391f5e41c450181ff16a60b4e05c852a848f2f9c5f582d31672091c5bf889718722c04329424797ce2fac1698b39140602a430e824717d221dc3108235174a109c1e2891c848f2f9c16982471671065630e8194848f228461c82470ca72c740fe8b5285a718840e2820303f22c745a98457221e2e94214865317d221dc32b82d316fd195e39e82950642001c010835301a6404c5da46539142080c61c8b1c815718e4055465190fe16ec055c86f100202aa1d9c8950073031401c42439146085a00ac63108ae10cc44e8243002a3dfa037c3b301f201ba325c8851835191622b863b06d613a488a46359f5e045450190710ad602ec158406f80de05d2315c0f10275189e3fa87d31081185645189f68bf30d044508a728067119496a88890066034226ec54309b9016602c85948b330d6c2cc437d86fa04fc21c87e90bd2179c392871b065a01dc20987d110d61d240cc45f3901a200c09c45ed912e19922f2c40f2595178e3a180c88b8f1cc442b4513810e05540408028825b04b42e380010a25161689b841c89f71bcc2a584da893f0584501841b8176030401441bb8d521a9c24340f78c7218740e4887f04da3c1407887df0fca03da087c43f2362185c0e4855509f6127c08790b91006106a04fc09f0376161402080288a3b218443187f50e7214722e3c6370aaa185c0e481ed06524ac40f445bd9126))))) (q (q (q (ReplayFast.packedGroup 6 0x48f47d745f799162b2c65045f38e4a1c6c11245c9912e1f722e0c203166916de2cc8bc686730ce443e887718610ce6620887b185d022e19c808a8aeb108c2108b7280fb01f48b085748b67088455b45b196b221ec5a5459f96b221dc5ab423d887e187450190711f5e29c411e424f86721d34127459990f621f45f8459790f62cc22cacb7710f62e122bac00100fa268c015855d88aa08fe38f87d9047d0c660fe831910f621f465a4319994a21dc65341ed840607f4628407d80fa0c640f645298a52301c0fc8bfa8a53080c0fe8c4a89ff1c4c183c53709ee248c78341ed83da01f408e8b19040616cc59a41ed860e01f40f68b0f0b66149a27bc601131e256427f430789ee0c1c03e44f789ee01f42948b2300fa13dc294855d10ee2c822aec62100022c341508b208a53080c0fe85290062034c0008b3d16522cfc39e8877052a0c843108020854314dc15045298c02313c6288537003a21dc3108a0d131e19342d8871f1899149e1018b2a89ef01f4450800107362af427b451d84062c9a27dc62100f22172278c44f108e310a1dcc05f220a0ee2268c6d309a1127e209849289331f7c09c4307912e0c1a246c5371641023e21d808e831304140c44485a6aa4d7a1edc87f07b508c61d6823087a30ff488342f586420bd20abc157093d0b1e22682c684571a241154077910201da1bec87f06f90e664028598807310b401c4177852e05da11dc45b04750cb643f832c8223211c08840ef87ce03ba163c145058d060e246818286b710f4395885686b30d640fe8c530ab6327c29b8ca486b330b429b8c2e81b321fc06c4333852a059a194c42307310c1e319810f0c3a3ebc8388f0504da1f7409b923d0d5a157411084f10be6167a03ec00118a601f4087861d14063ebc838823d8fba32f409b4167885607141a983d0815b349c43b8d28814f2f745ef873d171d012e88a8415014e0ca2024c23d009601241a7407d8a52172427d89a30a5217240b3863300fa02b424c84a5236a2054209840b12961472056c07d01c202b4629407d839614a42e481670c6600042938307233e4454209840b082a1fa403e813312960e140f4848509e63dc44208fcd019a076440685930b810c1e2e486330b2e12941ac85e9102a0c1c660416780020ccc4d185290b924d8c0b38575156e314a03ec87f104220b41ad85951f9a17a4922807d10ad14a6000863f1126153c62981c909d2187443f88930c66149c29492f70b6e23342e0459b8b9213ea24cc8211072166a1adc82110724bd2199c4e918a508fe24c8a0280130a5c0044213889a113c5c4409d8b36165493485550425002612b823f0012107a016c333013a095c016423f86b6096411f45eb8bce4a7a114c2290e4515e62aa85790bd602422bcc0430af117ae0338c3e8a4f18cc294852725ea13c4368921a8b7317dc2dc45d1839a239a2e5d2330b35005e00b86d48b8f0fe461b45c18e161d8a035d23b00d6166a2dcca99083d031614c80c48b2f167c40f8596860b21d446841e182ba100418281e08b4b17042bac5550ae9128614b84a08b231cac2fe45758fce2eba2b5c63f0ad508860e688de83c710f43f285c6820f088459b8b1b020e2e8a014c43b005202fc08f81e28ad7153c15790ce8a9310ec884437b8c3a20341bd813a87172d342d78b5082db0f740b643838716206c1c1453f888e113c536451d84c215746664505867e0b72109c5e90aba084a1fbc80d0b350dee401881507ed00f6282803c814f17ac0534331852e0cc41bd43f78236121a1bdc43b0d7d0d662fa8ccc859717344b2416182c20dea05fc0b9017d09061ac8ab2821f170408740f38c6e118488a91b502ce0902005c3ed0fb21fa40678ed1059632fa000c0010c7e002c349834700b3225c1fb91e280170004079805913460ccc22a800a81e70164181843b03be44341b680010b9a14fc0ff8bc1177e18747d78a03022a02e429280f30a3a00a4429881b0ae914fe2e6836d0876077c8868001169e2d4430e8faf1406045405c80290a4a14742ba880d0275149624581208a3b00a42e68575104203ca1bdc1570051097e5ab81fd164107b65a281fd161d047658c81fd169d016608e823500b103ce2e581ec80b3047421d800104be18cc44b871f0c3a3ebc5018ab7059e09b4241856509ca48ec2ae80f3103601647f9425f9d9e04720f6c02901063ed208ec001134604741118001134617341b6910d19a207b40ff8b4f16b22d145ab853702de1c4478284871f5e280c40a8115017215d401441ed844600044d185cd06da10ec0ef8525177a3ebc5018115017200a404181610aea06fc41284e083c317341bd411d86da3ebc5018115017200a40b0808790121f12000c637010e000423085a52229000604385b3010e14fc0008875023a081c43d825f1645047643a811d04be2f2208ec87704462f1a000c53f010e00041038b0f023a07842ad8b2283c315245888445202a2c4c21083c904462c841918961003904b621d86170b8207840969108800300042ad8bc88003047442c8000823b18dc88a81ed082a031405640018876039c2a4811d0446000455b85250aba2ef42e48ccc831b152c28e416b8b0e1e1c156826102d607a40c680c48a93161c2c8453f810e0db407e452b82ba1f1207ec2bf082610040ae80e102b214ac07e4503803a) (ReplayFast.packedGroup 6 0x70c45d83f1043606c40998b37022e07aa09fc21b065503460688537166903463f4843907ea21fc06888e1027e418c96784950a9d04960928540874f2f940d18bb2873711a41d3887d040e314c1cd8b0f140618742ad80a90bbe2c8c388862106e605bc5038537132a2c647df910d16190e9e234820718a60e6c35b8b20873f18643ee41eb83d605fa1cdc2071621017e0e5846501a205348cf805f25490b1e1a9844915821452006c011001a05e202fc05f076901b61f4806c8263189416387f9028a04c2067c4330fb21fa4067439589e2281a1c3c42b1ef90dfe1908f3e864f0c9c09c429f8c321722147c46310fe27941ac80b5081a0dfc147829f02710dfe43f87df23490d6633e875d077d012621f861d1e1a01221abc41d066b0a5418f8939126a24844ae82bb09ae0ca207cc89301f10bce1f485fd0be62682088c92902220bca196c4471605089e43f822685f703fc23640f190fe03c215ac45f231622bc2688872856704f40df429985662a9c185840b259e0e7a113c8dd1016465c1f485ef0bce1d743ab839902721f94550884e81e316ec21e80f105f6089c20982992352126442842998bd21c8408d884d07b61f42097cb1f025e228c6118298856318447c34299913e1c7c14c889d0c1e10cc3168f7f0aca120c19e8b0a853316d453286ad119a1cdc3828a650b6a1f7c23a8015113a183c219862d1efe159402b847f13e6105c2fd855f182617d211ec29507fd07ae09e82ac825f2c7c44f8b19162a2c7c0978b21047a4584587823d22c207ac22282b10c1e10f444a84a710aa2c8c4ba82990e2221e439e801b0c4a1e3211ecb19028e184450284a70a4a2c6a097cb1f047a2c8458c8b15056a0ecc44a80cd025e0dfc8b08b23069621e4770423d963e08f40a343118c1e0c42193c45b04960f9c1128a948633103c14e81ce862325d400a423d912a08f215ac32516190a6629a8b1684830a5c22d824083d72c3c1918b14825f2c1c0588b0c823b18f423292a50f1e0d5a04dc09b015a156c08e40ad80462f7c0f5802300fa188415a80ad0622081c1018d251a3631c42d582ef05323ebc6838553025e348a188c023056a081c10181fd18e208cc64f40ad90f602b215ac023056a170416cc45707710ad60f5802300fa0d0416c82b510ee07f465642b58c42008c0fe82b50a510b660fe8caa856b32540d182ef028a1fe45048c8d11760b2435d8ca88533068c0a2832683d7026c449822304790476011811c82eb282445d86ba8137008c2e04027827e1fa421c868907de1f6455e849e8047081c0118875013605d401381eb1836091e5e381ed90ee2f220f5cc53004f05d40e5809b004621d422b8433004e14ec5808f0504da3ebc50190710d5a48dc39b81eb0e12107c1d3804e804f01f40f68175004e08fe22b82fa83db026c011820303772cfc43b8b3c82eb05d40158393134505d66238023013607b418c802300fa05d4300887710ea09b43e9843f03fa08d438f8c8f195e2b2c4c4893d13ee0b1c0dd417583fa05d20f6c023013607f40f688770406313a0ddcc9910ee326a0baccb110ee32ca089c42d13ed026e04d839b022504c64a186ba822700ac629845708660e5428e40f988721fa409f83dd06aa1c9438d8493044a091a067c49f019d026e01188750136080c09882231661026e01188750c7e1cac7828346811f202c0478113013613441d84023840e008a06ac32318bd02e62f1888103ae08442f385bb07b61f7c43587490271017621d80b88047008c31f80f900ba03542ad86e281ab01f4013802280bb008c0dd80d511de06ec06a807d03fa328c2d5861f0046180402e83590c9a26b44c581748377008c1c981fd18b105d621f887f14e209b43e981fd0bed017603b8022804f18f4232878f254a467c0e58433004e0bfc02f805c81f303e40fe80230376314a07cc02300fa08fc615842f08b207f41018b25039618f4952878f02ea03e420f888524562c9a11fc0231856008c0fe820311922c920ddc55b16950596232843510fe1fa409f85bb0e420cb205cc4650c7a0e1a011c207004500263958008805b0d5422e81cb15660a6421a856302c9008e0118bc9005a02e403e80231a6207f45bb8b4b178e14dc389837502ef45845c540e5856a2b02016c0b9073600b205cc07d0046006c0fe85ab1a6200b411180b881bf0cc406f8176817318045a58bc70a6e19344d59113034600745d681bb1715002619a829708ba10ec0e4848905b202e4004841f0622039428440f588ba03d2119c45d077100b66298023805a008c1198c4708ae08fa011c2330046311a1dcc61d20e212e47d7423384062cfa016c23300fa006c0fe85ab005a19140fe839b0c422d5c5a185370e260dd42ae8b44805b187403e801b032a41c47d7802d08ae12e2016c4310c4218045ab85370c9a26ac88981a3003a2d245a28453052e00b42e88264864f1fe42c7423380fa00ac0e5845707c608cc21982030a4e14c429b8b3d0c76458444d878f236a445423f83270772107a293c203086616ac31086010c9a26ac88981a3069a2cba1a0c433069908ce1a082330a6e080c59e423386820f8c2d586210c0219344d591130346080c59e8b2f003a08cc2934341868210bc015845718090f8e03e801a84670f8c800416587ba1fa4119894b044a059445745f9a0e2)) (q (ReplayFast.packedGroup 6 0x458431d9121042615840948713040a053c5c540a796f6029c5c7823d176105fe38f81ea82b32cfc59e8b29166a0a84595414f8c3e0dd40994141840a2eb208fc08309d618ec30981cb0fce17ec08f8559029e05641bb9115081610548d8850709dd047e093821e81ab108406e820501a9016e2d4805a81a3108406e40838106156c06840c98c6a11840e58faf0c3a0a4421f8115039e0a7420f87c90192125a04fc011023e027c0ee40d1810603442748401140610fc30e81cf01463ebc08a907122c2072c067863b055a466415a803b1fb2233492885f481a30b0c04140ab852a0c7c21083c9066a0ca420e895d0fa6265433884868107020c06882050155034659b808383b60504041916102fe081400d81050b462ddc5df8b8b07a603445e3417fa2c200840ed817f111e08ba0bfd2a5027a0504267817e83b7033c0ed8b7d166e07141028ba3178207cc00d91610611076e04181db020a081406781eb16ee2e745df88470c7645848908b8b175a14fc19941db83b6041459841db8106033c23481eb165a2cd45948575108e111c8b08b2b052a0c7c0ed88c3165e0d4c1e480dd0652006c4ad88930802057449282ed04c6372c069839d05e1063618f80dd87920cb2041c557010502ae0828bc081070b340418205015616840c68b7d1782115c0f9801b0b522f3406e86f305bd03765f280cf1746071406e418d8c82168410281c5019e168c2d7801b202a0afc0f98571175a11040f58b77173a300c5c5835309e210ac0038a07031a2f1a184cb9111862f945d98395074d02ae05581778c321ca42a3891e8157020c10281c5019e02ac5be8ba317ca2f0406ecbe303e6006c8b088c31722101c5d940ab9186020c0558205038a033c0f58b77173a2f1c310842b01ba006c80a8571175a0f5c5c540dd8c42033c5ce86190aa60df41b9817681072cdc0418141099e0372180cb3d16522cac59783210892494a06ed2a5027a033c06e8b2d02ff006c19c857b02fe265c4a289a51661020e59b8105010502ae0f984570396033c30c843322c218ec2b984eb227217ec007855f01561a1418040838612006c041832f057d020e184801b0802038407384eb0ae2162c1a5815d202a18dc30c82210b9a0d742d78c03010613721aec3390b9a172c83689cb20423e34824839d104241aa184c1eb0612230c2d18039067214c40d187f9141222ec0bf813d0e520d74197c40b0d2d0c262d1858303d618ec8b091210696162c01c83390a62068c3fc8a09117605fc30c813d26c646d498c840b1e920c2433d832f0aca41aa1beca07141a23d44a8898f0dc2139c32680a90a621432175c4f105d50c4e58d81fd16a1033e1af80cf06260df21c1c35f06fb09fc8b089a286273f4418940398c3e00e419c4313819e0d7c1898ab486bb17ac8da4339975a081459741eb967e08145e440cf86be033c13f9161019e07aa132c0190ec209941c8432b93fa1e32067c35f06260fb431f8ed10fd2033c44b829f19de3c4c13c857f04f604842a784a88627458401041178292045a183c08d037d0b6e30f801a85ab13ac132863302d214ba162c54309c5021641c83e080e309340428070804b41b401290728583123458c42b58c3a4664243427f804207ac4d1421ba396045c58941eb846a00aa0edc1bb167a2ca40948b3e83132f7443b8bde81f31bd442240d188561c4c058830680f32e1c03c802101a208d407c41338e3e2e42092cb8b10f62e6207ccb4503f22caa068c0d103fe07e47e88c6281a332241028fd1188901e60108079190e07f460e4079804201e40688bff03f208d45fa40d1853e026a047c68901f101e601089a2807301e40d140218042034401c8105171500e60108b87011e008401c829f015a2c3a01cc039011f00840688b8a8043023c01080d1020a2e7208ecd0910ee342a055c7cf06b9023e0688021173a023c38f8189003e2ada047cb1104062cb2010c08f004211941fa84390fd221fc05588510d5e04941c4408f804200e4010863d08ca072c629919f254a1e3c21b827f01c201f416a81db0266023c3c3821b05b60b1408e8313070620b40a641338c7a0eec65e850f07ba202c15a4129864204ca010c1eb020a07ac068832b17920ce40108001003610d431083f50582180c5e3801d141a263c3f488b30a162efc29b864d0b46086c0948bc08043008419cc877178d00862c5844f16ee2f1c0998bbf004210e43f4849a865707ac068889307ea10e43f485ad21fa231c5df8bc109162ef2160c1051fa22cc20f5c0d1065621d406180d103d60cac1608bf70d6e0ce2160c0d106560b04056432b82a22c545e4809b0c321a6c45985df00431c442c58621178e2ddc39e829506ea008429880d306ed0b0643a839e83d707440a88c5283c31f4c44b8852836321f468941658b4644c2099c6210e7a1c4c7a640d5863e0352068c39b040a03445c38fd116550346102839b01a22cb42ad8faf1e0641c45d58115174621ec46180fd055a2e6c00d813d022f1fe40d188e902fd034622282051fa2155c068800105821a24459816500362cbc59e81bb166a2cfc30f87f906461cf429b84fb0f1a168c38887f3166d03467e88439040a11a431f8b29063e045c59f837d10fe0d2c59e88e110fa034208bc1e1003621ec3f48fd107ea0814234863b22422cbc3fc81a31412) (q (ReplayFast.packedGroup 6 0x341fd8071063a173444b84330bfe18fc090801b069a0bfc30f8553007a06cc13781ad010619344d6898b00c21f4c40c848f091600ec8d5854f09b231b201dc5ff0c9a26b44c5863f07f610cc44b80610fa6123c4ca836f08820d34213846902f61c4401d807f00f2153a030c85300c233d2041c53917e22d5c08b8bb880ff435c7b382d1210901e638884270bfe14c4283864d135626b44ca898b0ade123c01d836506c6387c71183d91dc500ee7e182b7090a0a5401d403d8242225c01e4071912e18fc375882f0026153c1578cf4801b000c00780cf0c7e09ec13c889708660fec090834d09520034561854e809b2d1c017c1f91659001e2ff8003019e10cc44b802f000e1204836845500f20c845d440078006225c2b580130cfe10cc1fd800f019e0c7403882e90b8e1bac403880d101e19ec874804d000e43d43b78d1080e3033c5af404d8b8e1bac40690e9000e12d4857402f819e003c2e6800308660fec17f802f168d001e66980790c9a26ac889804d000e10ac5d48bab08122e6a006c27913b63f4c00681b880db000c44b843307f6015a017c34d005d00ee62a89e118c100be0fc800798d6319c634811718c9000e001800716ed000e007806d005e001c7818bc10916048400182cb16c1000e0368a030c3a10fc00181cf014224142748faf022a3c0c0678049005e001c0e4800f00362d2c5e0848b0b4604842ed803b178e224c3798f2b03ce2d847d583fd011a0a341db81788077003c0368a0301523ebc07f802f000e3c0c0678b4b1782122c09085db0aa6168c5ce84270c3e180400187130a6e13fc27b864d171628344d6803b13162f245b0856f036a0ff437c8626805f001c0018bbe800f00bc0078006805f07fc017807f01061734036800f1e062d44245812100e22d040468bd480e3280c0548faf01fe3c0c5a8842302c6069c5a485bd08860f245ab83250e2614dc276807112be159c27b4083801e033c5a3407f83fe000c0078b4e80e3161401f403b8c3a21fc21f88530fca1f7c0e483ad044e118c1ac8097092e3eba017c03b005d00fe221872e807703dc036402f8076006c00781ff16a2168c2a98003169e2d6462e8cd300da05ec0678faf140603fc054802f16ae3f540d78fd90e221b9c3e9856f1312263488989210e9601fc0d18fbf0fea2d245a282590dad00be2d18537005e193201dcf0300d900be19289b5118226b44c589951356444c21185530b4615bc3e984870e220aec15c8405007e13b41b3852103463242001c00f00062ddc003c1ff1685000e001821d00d9000e00180cf01062e742138bc70c46071c0368faf1406012408a841b00760d2c5c5807106d22eb41a98007005d00ee0368a031f5e045420d800301063c0c5e080cf09d600ec0248bc70c46003c5008089024214e412680811e062f042ff8faf01fe16bc8d989ad135e262c45e856f0fa609b41fe828d05120c7418d40898df20ff42514083801e000c5a54071801e280201dc5510aa600ec319801a800707fc0078003168a0d2c0678b4700da18fc7d78a03009203fc08a80a9083602ac5a483690201000e00781ff16ae0c940678b47084601b44e1861b03923c0c7d78a030092045420d80e90112020c12e8a01049a029c29c8121000601c400d82d702be2d6406e8b48814f280c7d78115083602040ff8f0316a217fc05391b30c9a04842d086f90589029e19289af117a10fc1fe80b506360a32041c00f00da270c5018faf022a106c04480e909d607fc7818b510bfe10fc06785310a86141c090838b093646cc3e98a01010626b2044c2db04ca3342041c24d01fe2d445a38935131610742b78b490aa20f94393803b0a361332036c00f156901366478c91003a01e2017c2cd1791009630284d3070d003e0ed800f07a6047c00784650106009429882af0ba600bc091919f1f8a09a493a88d502960702017c11f019a020c01282af019e003c232919f01ce03840db85d304d20f44044802e80731f9c10f40258106003c08f863f22c20d2c2c58024805f15f4472804c804b1754232863d10fe0a640a6906303562094270854e801f020c007801b0b861554017400f8072020c06a8fc5120a077c20681190816048c30b827522c20eac00780410baa0b9c10f83fd105a206c4be8345004900e605380391652053c0ee40398252049c0e2803901aa03340538083019e056403680b10baa22843238efc80db2e8422b83fb1876228419d8343114e05fc206806c82b3049c01c80d5019a029c04181590baa02c432388931df905661028bbe8253029c09481ea824f00e406a8083019e2cfc0ac8457166a2cb42998b330c76230c2b985d3236a2cbc0938089027a0d4c0e083c71379056606a8039167e029c04180cf166a2cb4299842716661bcc59888930fce0c2c179857f078e4584597897d065900e60538159029e00e40ac81dd840a2dda0edc71f01050566041871f02b105fe5d882eb171d056601c80d5019a029c0418205177e02c42ea88931dfa3bd42d4854b180500e6041871f014e2cfc2ab808311261f9c17980390b522ccc2bf81c2829f30ec1a18b5a825330ec1a18b6e81ab020c37480a781063c0c31d811f0c3e020c8b09121004205640e2842902fe029c06a8b83172e0bac5dc40d5a2c2008431d9121010604a45b88b7501aa1c7c5bb41298a6e) (ReplayFast.packedGroup 6 0x4c01780a700564584053802b160e2cf40078b2b0042007439e8a0b1252008c59782ef0036000401880d30601008e59e8b2b003a282c4948a071316029c0158021004e2c1c011861908ae155c80a801b013a18ec05e91151652034c17a40a7801e000c0538371164d029e1a08b2f001e000c000801b164a045c608402f81562cc4009c0a705b202b412f80b7003600041a0802f001e033c0098044805f003c0678faf01fe280c0548621005e2d1c5a28b0916922d0c00e83cb06a6109c48e8a070e2224d41d78486805f003c0678621038e07f40178b11161e2c4c21383d6816f02b400780b7221a033c1a080c103fa2c4c08b871f062503060078b4716120bbc5a440b78b06003c003871f0682086c58d40a78c3a009c05b89a3162a008c1c180c1003618dc05384eb0b65030600780b7162a0e0c5ce89a305de08cc5d640b7978e1884007800322ca44340008bc118ba2efc00d85a30a6e19344d59113003a068c5c58071175902ce0ca889b0006007a055c027167e2f240568b230156008a056c00f1d9e000a055c1fd06d62d6204ec433160e2cdc0f08aca802718cc275843108aa186c0e48013112e27942fd82210cfe20343af82d50b720e4406082f9013a159423e40a78b4a006a04dc893003d01c630e800f000600a60f180e30c3a0a5c21d81c908b601c48c68ab3005205a412b80e90999025e2a393188127056c9bc407f843a011203ec21d004501de1118002804f03dc0138c53001e01fa02fc00f05a6000a022c00f00fa000400140278bc2009a017c00f00062c32013c885111e009c00380b30125009e01380f1001e033c0018b10804f009c1c9802f04122c1a017c35f110a10cc017823f00bd00be0e884590135009e2b48006801f21d4022800f004e00bc03b88d10362047203bc00f012e00be013802f008a21d4053887d00ee306c4778c8e814f00bc007804510ea01dc60d88ef191501de43a915f001e01140108ab4804f01dc01386b7001e025e022802f0b621f84010402f812e00bc0078599048d025e01781e5001e025c4778ab4812f003c0228ba910fa2e7202bc6e7071d00be03b81e5001e009c35b8ab4804f003c0228b9d10f62eaa007c02f012e003c01388750186167a017c00f004e08d404b81f90375003e0178027008a2ea45a3887700422eac082828f001d00be0178045004e2ea443b8056804f21d40138ae5001e01147c18b5e805f0114017400f808a2c440078ba080c304540e5863b055a15dc07e80a323310116053804500c221f40f640a18dd60ff4129822501aa0f040d6828c80c3011403080a70b6d01160568875008a018405380a10156083c0fe859e815b011403080a70376080c05040ab80c2029c5b6887716dd028603080a7164221dc591404588660184053835f10ea0fec38f81050b3e02840fc8c3908fe06ec167845500920d2402282550242122c0c440a180c2029c5f1887717c9018643a80ab003e02ac0d7835f044621d412284e900c218fc05080c9049e0402050c0ab014e018478180ad035e1b9c5018faf10ea06940508f050e3609b43f287df048a10fc0e4835f01c221d42d881ff177e02dc2338986816f03542ed852480c302ac43a8061003f007c0d24061815610c443a81df157a0de4572806102422d9c2458b6481570334053811903d6211c6298ab50c86192443a80b70b2a07142148001045610f4108872b03ae164400d81250fa6179c0569121021a154c055856f1312264448088fb052607540e180a90a09033608c87e1014e046405b81eb10f605dc5df80b1038a0a8c0668427108e314c55a86430c92049414a844f0c764484055816712022f04479891b0bfa1f9c2ea81d50e220af477c4119814e05dc011887502322af4585411990ea2af408291e281cf0fa4112838c81c33ebc31d81a520e2280c08a80a301fa305204fc40101fa057404f40dd99961b5200fc01f030503561f48225108502de2cb8b3e815b2f0443d8be481572eec43d8bac814f21d48af807710ea029c43e81ff040a2d5c60d8b3c814f025c03b8875178e2e2c07b82cd01e22ad46298b31177e2ddc01c8025178100e607882cd053200e40d392a4812f03c404b409b86de00aa04bc87522be01dc049c43317f221941a44089968a07fc5c54083879210845018faf015203fc1ab403b80760084600407f81e2000a01fc8c1084200fa03cc2c1025d01c60e6824080db072c250403d912e0c4201dc35f04fd008e0bd80ac801f13d4011400782f6026a001c0030e3e001c5be803d0006003c7c183fb00c216f43f1803a807b000c0078007008a00ec2d78b78801f001c00781f91651003e0078b43000f000c01e828b0862001c00780cf112e280c1b78ed1069a3c14054844108aa0c743888b5117462f940998bb3038e109c423829516c500f6003800f16a207e459b400d89e63f32003c007000600f4006806191363c142ed86f318721ebc26d400d801a00f202bc393175500f600380450005001e00780070b5e0482003c0070077000c007889720e2280c7688f05007608747c184b30f5e241404984a9024100ee001889704da3ebc067804908620fec007805704aa15ac0d9882f0079001e003800d80060fec0078f1323c5001e0038003112e15ac009800f00da1bac87480b7215d001e0018ed10b9a000c003800f00da)))) (q (q (ReplayFast.packedGroup 6 0x281409b409f8c62225430786610b8a0f9c2b2840b03e2146423540978c4a05d476b4045808a0cec04f809708ee003a04bc09708aa2e7a04fc897085a025c974409d88563c5415d4097867611e41f7800e808b011404b8337004d025e19b8097007a2d1204bc89d042e18b453285b50d5a0cf41a183370e6e3dfc04b8b2b03ea176458740978c5a183c532843307aa1272049c0351e620852046c00310f201f2044c00703f60162043c087004e031c0174087940602a430e807f003a0d4c16c80710896071c0178a8d00c2109c4368897157a0fe4388807d05fe0dfc42380028107222c007408180b201fc00e82ef00050006000812e80ff00045db407d80022fb203cc00117b501de0008be080e300045aa406b80023482030c0011701017e0008c1680b7000459d405980022c7a027c0011a7d01360008bd08093225447640218c1e008201fc22501250036000802900361734027861d087e01241cb8ba7001a055c02c400d800200a400d85cd0c3a0e5c02d8bef1f5e2e0402f8bed10f20c9404f8b550c5210fc5ed84e9039e1c4c00683610e722e547bb804d141e00fc5db405f8b9a16f40d781a707ed016e06c808710fe055c7e088b080b30fdc05a81570b9a18cc27583f7041a20543e2405780022f145c0831f1729013e014801b06f600a400d805706da038c02740578052006c1bd8029003614ac02b85cd00d6280a02bc02900360db4062804f82c21f12014cfd10026303444a801380022e9c0148981002500ee1fe80f88053001c01d80130052015c064800116aa2edc02781490ff23f644d287d3127e3ebc49a83c480af00a4003803b0026054c115804f80022d545db8bed06a60f240a483a4805300ec0038625002600a4024804d035e1d3412c86e7101e1b5a026c0011702111c5f68879064a2dac0008a0307d2116c0aa824b07422f4402680bb0836144c0af80ef223501360008b810c3a2f6c27483190e2614d419540298052004a01dc001002608c45f740298c3a00a2010c8950275004e76a80131fa200760008ba680270084009861d1f5e3c0c5019071003a004c2c1803b0586280c21f861d039e028c1ea8faf022a3c0c0e4863b0bf6157c7a4852e80770b4c00940218ab6004a00ec0611fb1004e000803b00420074234835f172a0c3444c8a031f5e3c141248012807700ec49b802080770004010801d06be2d540e3803b17de211c7ec8fd5112606bc11187e50e3601245c0804d176e05243fc83c9058d013600080a116d500ee00084fd11022e0413687d30a7a020c5db402180423b54013c0011729008676a8001003a009c5aa80010c4a211c222861d0842071c5f6887906460dcc0688a07141e280c7d78bb7118202a408a83e923b22dac0108b81017e057c128803b0782203c09d403b87d2057c12880811fb5009e00080f717dd007600e803b004d01160008cc48077285c018cf83005f00045b5402b912e003a013c01d181e0074011c00106be17b2010c99501c9004e44c8f050e3609b4356843f039217640d787df0dce0354009401d9daa001a009c3c3199d003e0008664800f00045e2400397de00060018007040e07fc2348c531612004c00d8001161e41c40794001800e081c001800f08d2004c00d804507062c440ff8b09202a2c4c1e480010aea2c340138b23015e0a54194895b0812062c5908739012d004e0038003040e07fc5849161000e081c00181ff00761084587802716462c242348c53001e004c586818d04662c4a009c00708d2000c629843f040e009c5918621221a088c58c8b2100f2180400e816f0b461c448d88b1a8007001c001801308d21f82001c007001e000c000801b03fe004c0a9916516a2168c0138b59221a2d3c62e861f00462d5c29b864d1356444c0d180711691004e009802b0042001c00780030002006c102802f00621cac44981d70b7608442f387df22422cbc14d827100ae0342009c02b0042001c00780030002006c1028469005e00c42ab8b2b167a0c8c00980d118062cbc2ed815b07d20c1c0e1403180be00aa017c02b001e000c0038205004e0b4c59f402b800e003c00180010036187c0ff8469004e18fc349808916b245948868c5d16a22d3c2d1801d16ae008e003800f000611a431f82230d25007600785028027187c007805a800f001c009820303a2314c01584570866225c23f83f91615004e003800f0006004c00e800f0006074431f80210d26002c0264013801e000c009801d8606001c0e887e08027001c0098105001e000c0e880588027001c00780030002006c30181d1004e18fc0f586931716004c2c888931782075c108810d0aa6168c2f387d30ade44844c487830281004e013800703a2003c0f580030002006c3018bc7003a281c4c58013177e2a2c7878bc10fa604340b24013804e001c0e8800f03d62f1c39e801d141a263c5048941089e000c21e863f0d2610a4000801b0c3e180c0e285370c9a16842d185a90c762f0460191212362050438883530ff20ffc60c81c305c60ff404682b30745002630e835b0012013c03640078156004c011800f005e2b9444d8007160e03b4001402f8156004c5988023801e02cc013802f004600c403e8b148063003c0a98002805f00bc03f801a805f008c010800f005e2eb41778077162900be1198023801e01dc4d140138156) (q (ReplayFast.packedGroup 6 0x3cc00d80df0101003e0268057000602f40118007088e00fc005800d12b6444c431803b0e72009c007819f01d601b403784cc80af01342ad800a809b008c005804d000d011601180070016003402c804500ae00fc01180070016003402d8081025a006a02dc03f01ea002a02bc00b00ba00fe0118007007e002c026c00d0ddd00fe8b080610046001c005800d00b2009c009803f008b07ec038403f8016008c003801d001a01641e7832912b6444c03e803b0ab6000a01dc3731ef200ae05e807080470d040114015802a00ec2968c9d00d6014400a802b0205005600a804c805700ac026403b809a0484028804d024211a41d981028073004c04640359d060002016c201000100ae1d98120805300d40c380928027004c3b2889f0061004e44f83411126004c0d786e7013600a4133801a80271a4c00986e307d21c6c392845d02b600fc248819904a600ba009cfd5002634cc00540139faa224c00988550c1e002a009c02d1126011401587e50272004c01d87b91faa00e4206840b0866015c2a686e280af08941f480e7077a094c1a2402d80ae183c01640578026224c2f288548077224c02280390dda1b9c37a8139068200ea022c7df073217a4427403b8cb60d1201cc89300261eec37a802f0026224c3dd86e70dda183c0d488550fbe20bc20781390e1e17c432f4013913e004c37a802e8027004c44f802d9faa002a009c02d0eca227c018808f1126099c00d8013001500b63b2889f00621e5c53a809b0dc500ae7ea81a90015005630780a3002a0482012c1fb04022c92011c0870017002c012802300560dc4017402b804600ac03f80250016001c078800300ae01f4046802d003a003c00d80d1064602ea016c3f5005e1fa4285813e80471b8c005845700461f6400e40238076008a015c02b0dc6230c005402b80160094105802d00550096012803900b6011453a405b8072009c012800b09961b8a01cc00b004a1b3c00180bd00ae01f4030829506420d04003808d05ee27a4371402580ae016c030800b038a01d4012801d00fe01f400780830036000c20380ba804b01fc02d806100ae01d400e800b0dc601f40e2800f22c2006c0138407000621fc166803900f2009403b407580fe015c03e80610016016c0a880070dc601d4001846522c209a41a584b7045a00ba03ac0750856071405e80bb10f20c9414a873d08120dcc17b895b141604448ec40758882110c224844d000e0114001888b1259015e02b803b80761b8a02bc00b0eca230c018400b80b60d1c02b80750d26002c01dc765068200c2005c0790016018405880030c1201c403e871300560fec01d842b08a2211c0e2829506420dfc04e835105f5002e61e800b005501d61a382090d25015e3498ae5053e00aa01dc027008a3202018c08900fa00ec01880588077022402c807d00fe001c44980a500b610940e284430d26015c00e8353007610f439582110172100c3e9800300ee211c086841d126624ec13188bf05261b8405482dd067e00ba01dc89300ea01dc3f385d5007600ba03ac061000e224c0528057003a0d4c02d8425038a110c303810d017e1f4c3f287df083a01d4499893b000624f44bf88bf108e1b8413180af05520a541538729004e15c411c801b0116154c50882370ade16247f740bf91260c5c03c802f0afe030202bc8930fd243f41cf83f500ad0296468800c80af231c02b408980fa05ec04480a50dc502f631280b2814b05ec04d408980fa226c044807d086601c422b8481068600ba044c17b00fa079405e8089068e021c0528f13005d02260bd8088817b224c03e40b3801e006a057c0790162016a025cbc104022cda00fc54d245e4972007c01f00b602cc02c804b001e0804003400f912e1c7c007859b15ca015e03c80c100ed007e0598059009600742c182d9000e0f3c210855b0006111c0878077017a067c013801f00ae11cc4ad9113015e01e405f80c18916013205fc59b094a01f43fa8f18815f02cc02c804b003a0b6400383cf0ab602f40cf801f0006111c210858300ae11cc4ad8925004e443410e806100fa0bd420480d3032e01fa02bc027000e0c8c02b8223015d007e0038875003e023205ec04b0166043c2fc404b85c2012a05dd161004d012e0a8916101661b8c7d780b300b205b403f8007079a000c3718305004e001c059863703961b8c80a8587025605ac03f82ad04c207a402b806109e6012c2118295065207644ad85fb097e062a05bc2c90dc502ce20080b302ba17340df81bd00861442059c3fd0166106401740b3904217340ae80b3184217a466640b387fa00ba056c31504d6130c2558ea2809f013c17e80ad000202f465680b303ea31e2059c0b71a4e10cc027860f175202ec6a080ad000202d405180b31a3a34f40988d38817b013c05b803d1a4d02ee02780b7192e349a05bc0ad000202dc0fd8cac816f02b400080b7040231e205bc3b3009d02b6741804e80fb01f40568b57016e0ecc59e40b780fa02b45ab80af0b0600545e3805104022c82057c0af003502ce44a8a70815b02b403e80b318522c82056c1e523ba2f1c0598b21015a0d7c00640b588621852059c0b303f62f1a059c0af003602b438f807d113a325c5f8843317c604c44fb8bb8815f0ea403e40ad97520bf403e40ab8c62029e3078522814722544ba40a185fa) (ReplayFast.packedGroup 6 0x216c5f24011808206440c98090800b00d405a80490b3a004400285dd0396004c28c801d812e02e404d80b5016e00e2009c0b5009200d42ce8005039600442ee838108ba026404b80b9016e09dc01685190215003e0248035016a003c2ce80ab0009003e0078035001220bc0248013003a007e02480b7006202fc09a4013801220d400f400f801220bc0634003801e000c004882f0181003e641803500920264007825b016e004c19e8337028600c401780dd016602ec02b402f80fa011a007c003014a012405a802b006a02dc017805300b602bc47e84830146004c028800f01320a1401d8073007d016e002859c805f01240178003014a00d405a80b70026014c09a801d00a2028c057817313ee10bc03580ba800710cc00180a5016a012423f89f708ae05ca029c0a5016a01240a8811302e5000e0528483002602e4024802b006a02dc12d8053018a000c04c8143067a015e06080bd0fca127439b4003814a012401584830052015c0e48235059e000a02bc0b7009200ac01480310269014e2418455066e3c5c23f8099085a0332023c0c30862139404740418116067473880451cd500f605980a6803b0004007801d007900e62fd9199007220f201dc0770076016c83c401f8f22007a01fc09d0086420c04e8187247a3e8a01ec0cb1d2100760c8819d1ea1005e000818703423cdc01a8001033a061c73281a11e6e3ccc01d8f35012e007400b854915bd0076000818703423cdc0ce8e651e6600ec79a809b1e7611bc04c80b9078e00f41428045003900f6764834f0132120c011800d16624d8c8da80b100f6102c20a822916ed005601e801500b6022200ac015008e00fc01e817b0132026c02286992186015c83e92a704e609f482b902f1fea1e1423882a51e4601ec02080531dd1015e0c3819300c5014e1558580808f01c4856403f807a0114040403da16600f40268ec0807b42cc00a90e702f6026401d80890172026c87d803d1f5a019c06b86d51ede0d3c77f819303a6423c141906f08e22cc41f583df008e041a01ec01521ce026c87d817b013204f40be81871ede423c26a8043050601a4032906f20863cb49b182e508e2079c5a28b4b00ea27ca00ac5a1002a017403890b2802b168401e8053007e005402b806c802b0054754403f82f60264143803f20fa063c0cd80639f42035c7b0405382f642b404a8ebd01320a1413b828120d640fc807803b00c61b2486680531206447418788eb1e52147c04340538db6014c03782a315bd025602690ac80431b2c01092ce80d301a404a40cd826a00a2065c1931cd902767b2819321050226850804521a901ce02280888047008c0a3404f816601cc04e40379a56001c0274003806e000a023c0470005029e0538002805f00bc001401f803e000a055c0ab000502860508002813f027c00140218042000a02ac0550005032627c8002818f06a400140c5842e000a061c90f000503062da8002817f31fc00140bd94ca000a05dd16f000502e63278002816f173c00140b58b8a000a059c62d000502be3188002815b151400140a9912a000a052c8a30005028e3308002813b197c001409b8cb2000a04bc655000501f6308800280e7183c00140518c1a000a024c5d9000500f60398002806b175c00140338a9a000a007c00f001900b64028a94801f003c03e400d8066000c0068c970e3e2f7c5eb802d17620ea400d8131006900b61a0800d805a2d3c5df800d03f60002006cbbf06be00b400681f6805b000c016803d177d00b6001804900a211740168bb080a3000c10c8201166901260288000805b000c307802d17be18c40098049112a25d403e8bd7003621e42d3403380622e82016c55b166a000c019802c812725dc612404780ce011a048ce8f008a3a5203cc07920fd023e36a80da811b011473e40478c16024423d85bf0af100de31688b5008e00da045ce69009a3d3a044c001033a064c74f8f5b008601ea023c0470a8a18b428080cb03022ae2043d0f3007e42f2041cf9f009a39fa040c0611d5101fe42d8d2c80f3013474e4077a106011483a402b8056000a03ac40b25e1017e02f8411000101c601f804521cd01be01f8efa80db3aa401f8ebc80d700146658170802b131c00a40618992005202ec4c50029016e260801480b312f400a405789760052026c4b1002901162578014807f12b400a403b8956005201cc59301f500c617e8002805f0b6415880b502e500ae1218000804f1b2c967843d02361f1c42940258392072c011c025169607d4598401d8326061c79c400f8a6a0052005cf5503223a62004c4df015a0052003c48b0029000e004800b11de007400380030056018421180230012003c1ee8355001610dc0e4861d14061fa400985df01520e144b3807d011a1c44357891d004e08ec22d92cd064d00ae004800f07ba0d5400584370c3a280c3f4885f0bbd003e03f800900161874018800f003a44a43b28007011a000c02c802f0ff2051404b802b00ed00be05986ee805702dc00440238c5200aa00ec00b046a0022007c00b11de00260058023000e0034377800910ea008c003800b183600e2004c00f00fa0134022803f0046002c003800d0bf22adc7d78a030062002400c845d03dd003e026803f0046001c00e800b001a01641e7842100ae000c223800f08e60c8c01780270662))) (q (ReplayFast.packedGroup 4 0x540048023010a00341ee83e7020e001c0058b66801b006c025800b000e042459f87f9165d001e02680068017002c7af80611cd5002e0c8856d1d4d002600088330181001e0228e70800b0004419801e8007000401a8049016e02641f98004800300040568001000620d4062400589ca3092001c0090006000403280c88007012401a86d5000201448e34001807a00140248001006a002c0018007001e00440068f90802300040c98016800f020c003819d0119001e7c880591cf5000e0058049000200cc0028003000e00a2001c0030092000404d8035016e026414280110326001c00b40119f323e2c23880370efe1dcc7ca80211f2d002e05a801b009200040be8187030a002c4118011002616340078f4e8027003c7ab40119d1e163474d400b809200040c2818702fa00d4005800f0121002e0058f4e801f00d402480b709aa024c0218019014100360228f92801701147a940058006003c0248001004a001405a80b70016007428c931500621392005c005000f20bc00f4005801e0014001809b0092000401a80b7002220bc411800b0326067473c8e7708de031c010800d00aa39cc003807e8017003c0028049000200d4008882f0016026c03c8003004a022c4118097017202dc0c8856d0026145c2fd8027018d004e74d80551d2e) (q (ReplayFast.packedGroup 1 0x15241a780ad15bd001e00080350092001404f8098800b000441980bf00020124002802b0046027c02f4005800a00044198827107600d405a8049016e) (ReplayFast.packedGroup 0 0x152013c01e8097000200d402480050132000c1fc80070046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36572 : (runProg 6 (evenMask 217) (s36572,get4 s36572 0) p36572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h72 h80 h98 h99 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3026 124),Z7543,(R u1 Z3 1)⟩,⟨(R u16 Z789 16),Z3875,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1470 29),Z4924,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6466,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z175,(R u126 Z3292 126),Z7705,Z175⟩,⟨Z1031,Z4168,Z1031,Z1031⟩,⟨(R Z1656 u80 80),(R Z5199 u20 20),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6797 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z465,Z3472,Z7847,Z465⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨Z1954,Z5528,Z1954,Z1954⟩,⟨(R u49 Z2687 49),Z7029,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z568,Z3689,Z568,Z568⟩,⟨Z1353,(R (R Z4808 u8 8) u72 72),Z1353,Z1353⟩,⟨(R Z2188 u98 98),Z6082,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2856,Z7315,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3085 124),Z7571,(R u65 Z29 65)⟩,⟨(R Z904 u20 20),(R (R Z3982 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1501 29),Z4974,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6530,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z3308 124),(R Z7774 u99 99),(R u65 Z226 65)⟩,⟨Z1091,Z4314,Z1091,Z1091⟩,⟨(R (R Z1787 u33 33) u39 39),Z5261,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6849 u99 99),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z497,Z3531,Z497,Z497⟩,⟨Z1205,(R (R Z4747 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u103 Z2019 103),Z5712,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u126 Z2769 126),(R Z7139 u99 99),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u16 Z584 16),Z3730,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1383,(R (R Z4829 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨Z2875,(R Z7368 u99 99),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3102 124),Z7617,(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R (R Z4022 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1553,Z5053,Z1553,Z1553⟩,⟨(R u16 Z2442 16),Z6630,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z291,Z3339,(R Z7795 u99 99),Z291⟩,⟨Z1124,Z4442,Z1124,Z1124⟩,⟨(R u34 Z1830 34),(R Z5321 u20 20),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2587 49),Z6872,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z518,Z3575,Z518,Z518⟩,⟨Z1242,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1242,Z1242⟩,⟨(R Z2056 u8 8),Z5813,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2813 u39 39),Z7204,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z617 u80 80),Z3793,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,(R (R Z4852 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u124 Z2271 124),Z6270,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2893,Z7499,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3234,Z7663,(R u1 Z103 1)⟩,⟨Z986,Z4094,Z986,Z986⟩,⟨(R u93 Z1593 93),Z5103,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),Z6698,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z341 103),Z3412,Z7818,(R u103 Z341 103)⟩,⟨Z1148,Z4556,Z1148,Z1148⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z5377 u20 20),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6981,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z547,Z3619,Z547,Z547⟩,⟨Z1309,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1309,Z1309⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R u103 Z2833 103),(R Z7263 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z721 u80 80),Z3826,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1445,(R (R Z4884 u8 8) u72 72),Z1445,Z1445⟩,⟨(R u45 Z2303 45),Z6390,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 Z2978 126),Z7517,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3031 124),Z7547,(R u1 Z12 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z3883,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1483 29),Z4931,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z6482,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,(R u124 Z3296 124),Z7713,Z182⟩,⟨Z1036,Z4212,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5224,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6811,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z472,Z3493,Z472,Z472⟩,⟨Z1187,(R (R Z4734 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1970,Z5604,Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z7083,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3707,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1357,(R (R Z4814 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2198,Z6098,Z2198,Z2198⟩,⟨Z2860,Z7320,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3089 124),(R Z7597 u99 99),(R u65 Z34 65)⟩,⟨Z921,(R (R Z3990 u8 8) u72 72),Z921,Z921⟩,⟨(R u29 Z1506 29),Z4996,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),(R Z6578 u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3318,(R Z7778 u99 99),Z247⟩,⟨Z1105,Z4334,Z1105,Z1105⟩,⟨Z1818,Z5278,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6854 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z501,Z3540,Z501,Z501⟩,⟨(R Z1223 u20 20),(R (R Z4753 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5724,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u126 Z2774 126),Z7156,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z595,Z3756,Z595,Z595⟩,⟨Z1391,(R (R Z4834 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨Z2879,Z7380,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z3195 126),Z7636,(R u65 Z67 65)⟩,⟨Z962,(R (R Z4030 u8 8) u72 72),Z962,Z962⟩,⟨(R u29 Z1564 29),Z5063,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2454 16),Z6646,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R Z295 u72 72),Z3355,Z7799,(R Z295 u72 72)⟩,⟨Z1133,Z4472,Z1133,Z1133⟩,⟨(R u34 Z1834 34),(R Z5342 u20 20),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2591 49),Z6901,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z531,Z3582,Z531,Z531⟩,⟨(R Z1250 u72 72),(R (R Z4772 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u103 Z2061 103),Z5962,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2818,Z7209,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3799,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R (R Z4858 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u124 Z2276 124),Z6286,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u113 Z2928 113),Z7504,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3255,Z7670,(R u65 Z117 65)⟩,⟨Z1018,Z4108,Z1018,Z1018⟩,⟨Z1606,Z5121,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6753,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3422,Z7822,(R u103 Z345 103)⟩,⟨Z1158,Z4588,Z1158,Z1158⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z5397 u20 20),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u124 Z2662 124),(R Z7007 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z555,Z3635,Z555,Z555⟩,⟨Z1323,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1323,Z1323⟩,⟨(R u34 Z2151 34),Z6026,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2842,Z7272,Z2842,Z2842⟩⟩,⟨⟨Z767,Z3843,Z767,Z767⟩,⟨(R u124 Z1449 124),(R (R Z4890 u8 8) u72 72),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),Z6406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7531 u99 99),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3035 124),Z7551,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),(R Z4943 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6498 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3300,Z7725,(R Z189 u72 72)⟩,⟨Z1041,(R Z4254 u20 20),Z1041,Z1041⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5246,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2521 113),Z6831,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,⟨Z1195,(R (R Z4738 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1974,Z5613,Z1974,Z1974⟩,⟨Z2734,Z7088,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z576 16),Z3715,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1362,(R (R Z4819 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2219,Z6122,Z2219,Z2219⟩,⟨Z2867,(R Z7344 u99 99),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3093 124),(R Z7604 u99 99),(R u1 Z38 1)⟩,⟨Z926,(R (R Z3998 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1529 93),Z5011,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),(R Z6594 u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z267,Z3323,(R Z7782 u99 99),Z267⟩,⟨Z1111,Z4380,Z1111,Z1111⟩,⟨(R u34 Z1822 34),Z5299,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2557 113),Z6858,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z506,Z3550,Z506,Z506⟩,⟨Z1228,(R (R Z4757 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,⟨(R u126 Z2778 126),Z7177,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z605,Z3762,Z605,Z605⟩,⟨Z1396,(R (R Z4840 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2255,Z6218,Z2255,Z2255⟩,⟨Z2883,Z7489,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R Z3206 u125 125) 126),(R Z7653 u99 99),(R u1 Z89 1)⟩,⟨Z970,(R (R Z4036 u8 8) u72 72),Z970,Z970⟩,⟨(R u29 Z1569 29),Z5072,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2467,Z6662,Z2467,Z2467⟩⟩,⟨⟨(R Z299 u72 72),Z3373,Z7803,(R Z299 u72 72)⟩,⟨Z1138,Z4516,Z1138,Z1138⟩,⟨Z1838,(R Z5357 u20 20),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6946,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z537,Z3591,Z537,Z537⟩,⟨Z1254,(R (R Z4777 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z2822,Z7240,Z2822,Z2822⟩⟩,⟨⟨Z671,Z3816,Z671,Z671⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4863 u8 8) u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2282 124),Z6358,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z2942 u125 125),Z7508,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z3261 u125 125),Z7680,(R Z139 u99 99)⟩,⟨Z1022,Z4132,Z1022,Z1022⟩,⟨(R u16 Z1626 16),Z5139,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6758,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3430,Z7826,(R u1 Z408 1)⟩,⟨Z1169,Z4620,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5434,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2669 124),Z7011,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z560,Z3642,Z560,Z560⟩,⟨Z1336,(R (R Z4799 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨Z2847,Z7285,Z2847,Z2847⟩⟩,⟨⟨(R Z774 u80 80),Z3852,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1453,(R (R Z4900 u8 8) u72 72),Z1453,Z1453⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z2990 126),(R Z7535 u99 99),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3081 124),Z7556,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z3974 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),(R Z4948 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6514,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z193 u72 72),(R u126 Z3304 126),(R Z7769 u99 99),(R Z193 u72 72)⟩,⟨(R u93 Z1076 93),(R Z4280 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5254,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6836,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z489,Z3506,Z489,Z489⟩,⟨Z1199,(R (R Z4742 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u103 Z2007 103),Z5649,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2759 u62 62),Z7094,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z580,Z3725,Z580,Z580⟩,⟨Z1370,(R (R Z4825 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨Z2871,Z7352,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u124 Z3097 124),Z7612,(R u34 (R u1 Z42 1) 34)⟩,⟨Z932,(R (R Z4010 u8 8) u72 72),Z932,Z932⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5016,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6610,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z281,Z3328,(R Z7789 u99 99),Z281⟩,⟨Z1118,Z4388,Z1118,Z1118⟩,⟨Z1826,(R Z5316 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z6865,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z510,Z3568,Z510,Z510⟩,⟨Z1234,(R (R Z4762 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2047,Z5798,Z2047,Z2047⟩,⟨Z2787,Z7182,Z2787,Z2787⟩⟩,⟨⟨(R Z612 u80 80),Z3767,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1406,(R (R Z4845 u8 8) u72 72),Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z6250,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2887,Z7494,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3211,(R Z7659 u99 99),(R u1 Z99 1)⟩,⟨Z980,Z4056,Z980,Z980⟩,⟨(R u93 Z1583 93),(R Z5087 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2478,Z6681,Z2478,Z2478⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3382,Z7808,(R (R Z322 u8 8) u39 39)⟩,⟨Z1143,Z4536,Z1143,Z1143⟩,⟨Z1864,(R Z5368 u20 20),Z1864,Z1864⟩,⟨Z2628,Z6952,Z2628,Z2628⟩⟩,⟨⟨Z543,Z3613,Z543,Z543⟩,⟨(R u93 Z1292 93),(R (R Z4783 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6001,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z7247,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z715,Z3821,Z715,Z715⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4870 u8 8) u72 72),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2287 124),Z6374,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7513 u99 99),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3273,(R Z7699 u99 99),(R (R Z164 u8 8) u20 20)⟩,⟨Z1027,Z4144,Z1027,Z1027⟩,⟨Z1650,Z5161,Z1650,Z1650⟩,⟨(R u113 Z2509 113),Z6763,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3456,Z7835,(R u65 Z446 65)⟩,⟨Z1177,Z4672,Z1177,Z1177⟩,⟨(R u34 Z1936 34),Z5474,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u124 Z2674 124),Z7019,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z564,Z3649,Z564,Z564⟩,⟨Z1347,(R (R Z4803 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2184 u98 98),(R Z6066 u99 99),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2852,(R Z7311 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z781 16),Z3857,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u124 Z1457 124),Z4911,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),Z6442,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,Z7539,Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3028 124),Z7544,(R u1 Z4 1)⟩,⟨(R u16 Z790 16),Z3880,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1473 29),Z4926,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6470,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,(R u126 Z3293 126),Z7706,Z176⟩,⟨Z1032,Z4172,Z1032,Z1032⟩,⟨(R Z1657 u80 80),(R Z5204 u20 20),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2514 113),Z6798,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z466,Z3488,Z7848,Z466⟩,⟨Z1183,Z4696,Z1183,Z1183⟩,⟨Z1964,Z5538,Z1964,Z1964⟩,⟨(R u49 Z2693 49),Z7039,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z569,Z3690,Z569,Z569⟩,⟨Z1354,(R (R Z4809 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2189,Z6086,Z2189,Z2189⟩,⟨Z2857,Z7317,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3086 124),Z7576,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z3984 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1502 29),Z4981,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6531,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z3309 124),(R Z7775 u99 99),(R u65 Z227 65)⟩,⟨Z1095,Z4316,Z1095,Z1095⟩,⟨(R (R Z1788 u33 33) u39 39),Z5262,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2531 49),(R Z6850 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z498,Z3533,Z498,Z498⟩,⟨Z1210,(R (R Z4750 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u103 Z2023 103),Z5718,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2770,(R Z7143 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z585,Z3732,Z585,Z585⟩,⟨Z1386,(R (R Z4831 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2243,Z6182,Z2243,Z2243⟩,⟨Z2876,Z7371,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3103 124),Z7621,(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R (R Z4024 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5057 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2451 16),Z6634,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z292,Z3351,(R Z7796 u99 99),Z292⟩,⟨Z1125,Z4444,Z1125,Z1125⟩,⟨(R u34 Z1831 34),(R Z5333 u20 20),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2588 49),Z6873,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z3578,Z519,Z519⟩,⟨Z1245,(R (R Z4769 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u103 Z2057 103),Z5935,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2815,(R Z7206 u99 99),Z2815,Z2815⟩⟩,⟨⟨Z618,Z3794,Z618,Z618⟩,⟨Z1411,(R (R Z4853 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2272,Z6274,Z2272,Z2272⟩,⟨(R u49 Z2895 49),Z7500,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3235,Z7666,(R u1 Z104 1)⟩,⟨Z988,Z4096,Z988,Z988⟩,⟨(R u93 Z1594 93),Z5104,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2486 u80 80),Z6702,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3417,Z7819,(R u103 Z342 103)⟩,⟨Z1149,Z4566,Z1149,Z1149⟩,⟨(R Z1869 u99 99),(R Z5378 u20 20),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6991,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z548,Z3620,Z548,Z548⟩,⟨Z1315,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1315,Z1315⟩,⟨(R u34 Z2138 34),Z6014,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2835,Z7265,Z2835,Z2835⟩⟩,⟨⟨Z722,Z3829,Z722,Z722⟩,⟨(R u124 Z1446 124),(R (R Z4885 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2305 45),Z6394,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u126 Z2979 126),Z7519,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u124 Z3032 124),Z7548,(R (R u1 Z18 1) u33 33)⟩,⟨(R u16 (R Z799 u8 8) 16),Z3884,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1484 93),Z4932,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6486,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z183,(R u124 Z3297 124),Z7714,Z183⟩,⟨Z1037,Z4220,Z1037,Z1037⟩,⟨(R u34 Z1723 34),Z5236,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2518 113),(R Z6820 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z475,Z3495,Z475,Z475⟩,⟨Z1190,(R (R (R Z4735 u8 8) u20 20) u72 72),Z1190,Z1190⟩,⟨(R Z1971 u98 98),Z5607,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2719 113),Z7084,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z573,Z3708,Z573,Z573⟩,⟨Z1358,(R (R Z4815 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2199,Z6106,Z2199,Z2199⟩,⟨Z2861,Z7332,Z2861,Z2861⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3090 124),(R Z7598 u99 99),Z35⟩,⟨Z922,(R (R Z3992 u8 8) u72 72),Z922,Z922⟩,⟨(R u29 Z1508 29),Z5002,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R Z6582 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z255,Z3319,(R Z7779 u99 99),Z255⟩,⟨Z1107,Z4336,Z1107,Z1107⟩,⟨(R u34 Z1819 34),Z5279,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2552 113),(R Z6855 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3545,Z502,Z502⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4754 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2027 103),Z5734,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u126 Z2775 126),Z7157,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z599,Z3758,Z599,Z599⟩,⟨Z1392,(R (R Z4837 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2249,Z6206,Z2249,Z2249⟩,⟨Z2880,Z7382,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3199 126),Z7641,(R u65 Z69 65)⟩,⟨Z967,(R (R Z4032 u8 8) u72 72),Z967,Z967⟩,⟨(R u29 Z1565 29),Z5064,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2455 16),Z6650,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z296 u72 72),Z3357,Z7800,(R Z296 u72 72)⟩,⟨Z1134,Z4476,Z1134,Z1134⟩,⟨Z1835,(R Z5343 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6903,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z533,Z3585,Z533,Z533⟩,⟨(R Z1251 u72 72),(R (R Z4773 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2062 103),Z5966,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2819 103),Z7212,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3800,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,(R (R Z4859 u8 8) u72 72),Z1416,Z1416⟩,⟨Z2277,Z6289,Z2277,Z2277⟩,⟨(R u113 Z2933 113),Z7505,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3258 u125 125),Z7671,(R u65 Z125 65)⟩,⟨Z1019,Z4120,Z1019,Z1019⟩,⟨(R u16 Z1623 16),Z5126,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2496 49),(R Z6755 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3424,Z7823,(R u103 Z346 103)⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5399 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2663 124),(R Z7008 u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z556,Z3637,Z556,Z556⟩,⟨Z1327,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1327,Z1327⟩,⟨Z2152,Z6030,Z2152,Z2152⟩,⟨Z2844,Z7275,Z2844,Z2844⟩⟩,⟨⟨(R Z771 u80 80),Z3847,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1450,(R (R Z4893 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R Z6414 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2987 124),(R Z7532 u99 99),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3051,Z7552,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R Z4945 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6502,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z190 u72 72),(R u126 (R u124 Z3301 124) 126),Z7726,(R Z190 u72 72)⟩,⟨Z1042,(R Z4256 u20 20),Z1042,Z1042⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5248,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2522,Z6832,Z2522,Z2522⟩⟩,⟨⟨Z485,Z3501,Z485,Z485⟩,⟨Z1196,(R (R Z4739 u8 8) u72 72),Z1196,Z1196⟩,⟨(R Z1975 u98 98),Z5618,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2750,Z7089,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z577 16),Z3719,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1363,(R (R Z4820 u8 8) u72 72),Z1363,Z1363⟩,⟨Z2231,(R Z6134 u99 99),Z2231,Z2231⟩,⟨Z2868,Z7347,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u124 Z3094 124),Z7605,(R u34 (R u1 Z39 1) 34)⟩,⟨Z927,(R (R Z4002 u8 8) u72 72),Z927,Z927⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5012,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6598 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3324,(R Z7785 u99 99),(R Z268 u8 8)⟩,⟨Z1114,Z4382,Z1114,Z1114⟩,⟨Z1823,Z5302,Z1823,Z1823⟩,⟨(R Z2574 u98 98),Z6862,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨Z1229,(R (R Z4758 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2041,Z5743,Z2041,Z2041⟩,⟨Z2779,(R Z7179 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z606,Z3763,Z606,Z606⟩,⟨Z1400,(R (R Z4842 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2260,Z6238,Z2260,Z2260⟩,⟨Z2884,Z7490,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R Z3207 u125 125) 126),(R Z7654 u99 99),(R u1 Z90 1)⟩,⟨Z971,(R (R Z4046 u8 8) u72 72),Z971,Z971⟩,⟨(R u93 Z1580 93),(R Z5073 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,Z6666,Z2469,Z2469⟩⟩,⟨⟨Z300,Z3375,Z7804,Z300⟩,⟨Z1140,Z4520,Z1140,Z1140⟩,⟨Z1861,(R Z5358 u20 20),Z1861,Z1861⟩,⟨(R u113 Z2614 113),Z6948,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,Z3594,Z539,Z539⟩,⟨(R u29 Z1255 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),Z7242,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z682 16),Z3817,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1436 u60 60),(R (R Z4864 u8 8) u72 72),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2283,(R Z6365 u99 99),Z2283,Z2283⟩,⟨Z2946,Z7509,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z141,(R Z3263 u125 125),Z7687,Z141⟩,⟨Z1023,Z4134,Z1023,Z1023⟩,⟨Z1628,Z5148,Z1628,Z1628⟩,⟨(R u113 Z2506 113),Z6760,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3451,Z7828,(R u65 Z434 65)⟩,⟨Z1170,Z4652,Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5436,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2671 124),Z7012,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,⟨Z1343,(R (R Z4800 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2175,Z6050,Z2175,Z2175⟩,⟨Z2849,Z7307,Z2849,Z2849⟩⟩,⟨⟨Z776,Z3854,Z776,Z776⟩,⟨(R u124 Z1454 124),Z4904,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z2991 126),(R Z7536 u99 99),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3082 124),Z7559,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z3976 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),Z4957,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z6518,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,(R u126 Z3305 126),(R Z7770 u99 99),Z194⟩,⟨(R u93 Z1077 93),(R Z4288 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1773,Z5257,Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6837,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z491,Z3527,Z491,Z491⟩,⟨Z1200,(R (R Z4744 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u103 Z2011 103),Z5654,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2762 126),Z7121,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z581,Z3726,Z581,Z581⟩,⟨Z1375,(R (R Z4826 u8 8) u72 72),Z1375,Z1375⟩,⟨(R Z2239 u99 99),Z6150,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2872,(R Z7362 u99 99),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3098 124),Z7613,(R u1 Z43 1)⟩,⟨Z933,(R (R Z4012 u8 8) u72 72),Z933,Z933⟩,⟨(R u93 Z1534 93),Z5024,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6618,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z282,Z3333,(R Z7790 u99 99),Z282⟩,⟨Z1119,Z4408,Z1119,Z1119⟩,⟨Z1827,(R Z5317 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2578 49),Z6866,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z511,Z3569,Z511,Z511⟩,⟨Z1236,(R (R Z4763 u8 8) u72 72),Z1236,Z1236⟩,⟨(R (R Z2052 u8 8) u39 39),Z5802,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2789,Z7187,Z2789,Z2789⟩⟩,⟨⟨(R Z613 u80 80),Z3771,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,(R (R Z4848 u8 8) u72 72),Z1407,Z1407⟩,⟨(R Z2267 u60 60),(R Z6258 u99 99),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2888,Z7495,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3216,Z7660,(R u1 Z100 1)⟩,⟨Z983,(R Z4057 u20 20),Z983,Z983⟩,⟨(R u93 Z1590 93),Z5088,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2482,Z6682,Z2482,Z2482⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3384,Z7810,(R (R Z323 u8 8) u39 39)⟩,⟨Z1144,Z4540,Z1144,Z1144⟩,⟨(R (R Z1865 u98 98) u99 99),(R Z5373 u20 20),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R Z2649 u60 60),Z6953,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z544,Z3614,Z544,Z544⟩,⟨(R u93 Z1293 93),(R (R (R Z4784 u8 8) u20 20) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6002,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),(R Z7257 u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z718 u80 80),Z3823,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1441,(R (R Z4871 u8 8) u72 72),Z1441,Z1441⟩,⟨(R u124 Z2288 124),Z6378,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R Z2970 u60 60),Z7514,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3274,(R Z7700 u99 99),(R Z165 u20 20)⟩,⟨Z1028,Z4148,Z1028,Z1028⟩,⟨(R Z1653 u80 80),Z5172,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),Z6768,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3458,Z7842,(R u65 Z447 65)⟩,⟨Z1178,Z4676,Z1178,Z1178⟩,⟨(R u34 Z1937 34),Z5514,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2677,Z7020,Z2677,Z2677⟩⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,⟨Z1348,(R (R Z4804 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2185,Z6070,Z2185,Z2185⟩,⟨Z2853,Z7312,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z783 16),Z3861,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u124 Z1458 124),Z4912,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6450,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3020 u60 60),Z7540,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3029 124),Z7545,(R u1 Z5 1)⟩,⟨(R u16 Z793 16),Z3881,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1474 29),Z4927,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z6474,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z177,(R u126 Z3294 126),Z7711,Z177⟩,⟨Z1034,Z4176,Z1034,Z1034⟩,⟨(R Z1658 u80 80),Z5208,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2515 113),Z6799,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z469,Z3489,Z469,Z469⟩,⟨Z1184,Z4720,Z1184,Z1184⟩,⟨Z1965,Z5566,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7054,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3691,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1355,(R (R Z4812 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2196,Z6090,Z2196,Z2196⟩,⟨Z2858,Z7318,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3087 124),Z7581,(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R (R (R Z3986 u8 8) u20 20) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1503 29),Z4984,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R Z6570 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3310,(R Z7776 u99 99),(R u65 Z232 65)⟩,⟨Z1098,Z4328,Z1098,Z1098⟩,⟨(R Z1789 u33 33),Z5264,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6851 u99 99),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z499,Z3536,Z499,Z499⟩,⟨Z1216,(R (R Z4751 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5719,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u126 Z2771 126),(R Z7144 u99 99),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z593,Z3733,Z593,Z593⟩,⟨Z1388,(R (R Z4832 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2244,Z6186,Z2244,Z2244⟩,⟨Z2877,Z7376,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3104 124),Z7625,(R u65 Z64 65)⟩,⟨(R Z959 u20 20),(R (R Z4025 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),Z5059,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2452,Z6638,Z2452,Z2452⟩⟩,⟨⟨Z293,Z3352,Z7797,Z293⟩,⟨Z1127,Z4456,Z1127,Z1127⟩,⟨(R u34 Z1832 34),(R Z5335 u20 20),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2589 49),Z6876,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z522,Z3579,Z522,Z522⟩,⟨(R Z1248 u72 72),(R (R Z4770 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u103 Z2058 103),Z5954,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2816 103),Z7207,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3795,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R (R Z4854 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u124 Z2274 124),Z6278,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u113 Z2921 113),Z7501,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3237,Z7667,(R u65 Z115 65)⟩,⟨Z1016,Z4102,Z1016,Z1016⟩,⟨(R u93 Z1595 93),Z5115,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2487 u80 80),Z6748,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z343,Z3418,Z7820,Z343⟩,⟨Z1154,Z4568,Z1154,Z1154⟩,⟨(R Z1870 u98 98),(R Z5383 u20 20),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7002 u99 99),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z550,Z3632,Z550,Z550⟩,⟨Z1321,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1321,Z1321⟩,⟨(R u34 Z2144 34),Z6018,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2840,Z7266,Z2840,Z2840⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨Z1447,(R (R Z4888 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u45 Z2312 45),Z6398,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7520,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3033 124),Z7549,(R u65 Z19 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z3885,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1485 93),(R Z4938 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6489,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z187,Z3298,Z7717,Z187⟩,⟨Z1039,Z4236,Z1039,Z1039⟩,⟨(R u34 Z1725 34),Z5238,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2519 113),Z6822,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3496,Z478,Z478⟩,⟨Z1192,(R (R Z4736 u8 8) u72 72),Z1192,Z1192⟩,⟨(R Z1972 u98 98),Z5608,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2720 113),(R Z7086 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z574,Z3712,Z574,Z574⟩,⟨Z1359,(R (R Z4816 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨Z2864,Z7336,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3091 124),(R Z7599 u99 99),(R u1 Z36 1)⟩,⟨Z923,(R (R Z3994 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1527 93),Z5003,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6586 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z256,Z3320,(R Z7780 u99 99),Z256⟩,⟨Z1108,Z4352,Z1108,Z1108⟩,⟨(R u34 Z1820 34),Z5281,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2553 113),Z6856,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z503,Z3546,Z503,Z503⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4755 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5737,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2776,Z7161,Z2776,Z2776⟩⟩,⟨⟨Z600,Z3759,Z600,Z600⟩,⟨Z1394,(R (R Z4838 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2251,Z6210,Z2251,Z2251⟩,⟨Z2881,Z7386,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u126 Z3201 126),Z7642,(R Z87 u98 98)⟩,⟨Z968,(R (R Z4033 u8 8) u72 72),Z968,Z968⟩,⟨(R u29 Z1566 29),Z5066,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2456,Z6654,Z2456,Z2456⟩⟩,⟨⟨(R Z297 u72 72),Z3359,Z7801,(R Z297 u72 72)⟩,⟨Z1135,Z4488,Z1135,Z1135⟩,⟨Z1836,(R Z5347 u20 20),Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z6909,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z534,Z3586,Z534,Z534⟩,⟨(R Z1252 u72 72),(R (R Z4774 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u103 Z2064 103),Z5974,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2820,Z7213,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3811,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1419,(R (R Z4861 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u124 Z2278 124),Z6350,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u113 Z2934 113),Z7506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3259 u125 125),Z7672,(R u65 Z126 65)⟩,⟨Z1020,Z4124,Z1020,Z1020⟩,⟨Z1624,Z5129,Z1624,Z1624⟩,⟨(R u49 Z2498 49),Z6756,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3427,Z7824,(R Z347 u72 72)⟩,⟨Z1161,Z4604,Z1161,Z1161⟩,⟨(R u109 Z1905 109),(R Z5403 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2665 124),Z7009,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z557,Z3639,Z557,Z557⟩,⟨Z1330,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1330,Z1330⟩,⟨(R u34 Z2156 34),Z6034,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2845,Z7277,Z2845,Z2845⟩⟩,⟨⟨(R Z772 u80 80),Z3848,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1451,(R (R Z4894 u8 8) u72 72),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6418,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2988 124),(R Z7533 u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3079 124),Z7553,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3950,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),(R Z4946 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6506,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z191,(R u126 (R u124 Z3302 124) 126),Z7729,Z191⟩,⟨(R u29 Z1044 29),(R Z4257 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5249,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z486,Z3503,Z486,Z486⟩,⟨Z1197,(R (R Z4740 u8 8) u72 72),Z1197,Z1197⟩,⟨(R Z1976 u98 98),Z5632,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2756 u62 62),Z7091,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u16 Z578 16),Z3722,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1368,(R (R Z4821 u8 8) u72 72),Z1368,Z1368⟩,⟨(R Z2236 u99 99),Z6138,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2869,Z7348,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3095 124),Z7607,(R u1 Z40 1)⟩,⟨Z930,(R (R Z4006 u8 8) u72 72),Z930,Z930⟩,⟨(R u93 Z1531 93),Z5014,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6602,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3326,(R Z7786 u99 99),(R Z269 u8 8)⟩,⟨Z1116,Z4384,Z1116,Z1116⟩,⟨Z1824,Z5309,Z1824,Z1824⟩,⟨Z2575,Z6863,Z2575,Z2575⟩⟩,⟨⟨Z508,Z3564,Z508,Z508⟩,⟨Z1231,(R (R Z4759 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2042,Z5770,Z2042,Z2042⟩,⟨(R u126 Z2780 126),Z7180,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z607,Z3764,Z607,Z607⟩,⟨Z1402,(R (R Z4843 u8 8) u72 72),Z1402,Z1402⟩,⟨(R Z2263 u60 60),Z6242,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2885,(R Z7492 u99 99),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R Z3208 u125 125) 126),(R Z7657 u99 99),(R u1 Z91 1)⟩,⟨Z972,(R (R Z4048 u8 8) u72 72),Z972,Z972⟩,⟨(R u93 Z1581 93),(R Z5076 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,Z6674,Z2472,Z2472⟩⟩,⟨⟨Z314,Z3378,Z7806,Z314⟩,⟨Z1141,Z4528,Z1141,Z1141⟩,⟨Z1862,(R Z5363 u20 20),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6950 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z541,Z3595,Z541,Z541⟩,⟨(R u93 Z1281 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z5994 u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),Z7245,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z696,Z3818,Z696,Z696⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4867 u8 8) u72 72),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 Z2284 124),(R Z6366 u99 99),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7510,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3264,(R Z7697 u99 99),(R (R Z162 u8 8) u20 20)⟩,⟨Z1024,Z4136,Z1024,Z1024⟩,⟨Z1637,Z5156,Z1637,Z1637⟩,⟨(R u113 Z2507 113),Z6761,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3452,Z7829,(R u65 Z440 65)⟩,⟨Z1172,Z4656,Z1172,Z1172⟩,⟨Z1924,Z5460,Z1924,Z1924⟩,⟨(R u124 Z2672 124),Z7015,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z562,Z3645,Z562,Z562⟩,⟨Z1344,(R (R Z4801 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2178,Z6054,Z2178,Z2178⟩,⟨Z2850,Z7308,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z778 16),Z3855,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u124 Z1455 124),Z4907,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R Z7537 u99 99),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3083 124),Z7560,(R u65 Z27 65)⟩,⟨Z883,(R (R Z3978 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1496 93),Z4966,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6526,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),(R u126 Z3306 126),(R Z7771 u99 99),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R Z4292 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1774,Z5258,Z1774,Z1774⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6838,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z492,Z3528,Z492,Z492⟩,⟨Z1201,(R (R Z4745 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u103 Z2012 103),Z5676,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2764,Z7127,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z582 16),Z3727,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1380,(R (R Z4827 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2240 u99 99),Z6154,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2873,(R Z7363 u99 99),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u124 Z3100 124),Z7615,(R u34 (R u1 Z44 1) 34)⟩,⟨Z934,(R (R Z4014 u8 8) u72 72),Z934,Z934⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5037,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2424 109),Z6622,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z283,Z3335,(R Z7792 u99 99),Z283⟩,⟨Z1120,Z4422,Z1120,Z1120⟩,⟨Z1828,(R Z5318 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6867,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z512,Z3572,Z512,Z512⟩,⟨Z1238,(R (R Z4764 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R Z2053 u8 8) u39 39),Z5803,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z7202,Z2796,Z2796⟩⟩,⟨⟨(R Z614 u80 80),Z3773,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1408,(R (R Z4849 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2268 u60 60),Z6262,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2891,Z7496,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3232,Z7661,(R u1 Z101 1)⟩,⟨Z984,Z4080,Z984,Z984⟩,⟨(R u93 Z1591 93),Z5093,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2483 u80 80),Z6683,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3385,Z7811,(R (R Z325 u8 8) u39 39)⟩,⟨Z1145,Z4552,Z1145,Z1145⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5375 u20 20),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6958,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z545,Z3615,Z545,Z545⟩,⟨Z1304,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6003,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,(R Z7258 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R Z719 u80 80),Z3824,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1443 124),(R (R Z4872 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2290,Z6382,Z2290,Z2290⟩,⟨(R (R Z2972 u60 60) u62 62),Z7515,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3284,(R Z7703 u99 99),(R (R Z166 u8 8) u20 20)⟩,⟨Z1029,Z4156,Z1029,Z1029⟩,⟨Z1654,(R Z5196 u20 20),Z1654,Z1654⟩,⟨(R u113 Z2511 113),(R Z6770 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3469,Z7844,Z455⟩,⟨Z1179,Z4680,Z1179,Z1179⟩,⟨(R u34 Z1943 34),Z5521,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2681,Z7021,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z566 16),Z3668,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1349,(R (R Z4806 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2186 u98 98),Z6074,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2854,Z7313,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z784 16),Z3866,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u124 Z1459 124),(R Z4921 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2329,(R Z6458 u99 99),Z2329,Z2329⟩,⟨(R Z3021 u60 60),Z7541,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3030 124),Z7546,(R u1 Z8 1)⟩,⟨(R u16 Z796 16),Z3882,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1477 29),Z4928,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6478,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z181,(R u124 Z3295 124),Z7712,Z181⟩,⟨Z1035,Z4196,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5222,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6809 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z471,Z3491,Z471,Z471⟩,⟨Z1186,(R (R Z4733 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1966,Z5599,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z7082,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3696,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1356,(R (R Z4813 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2197,Z6094,Z2197,Z2197⟩,⟨Z2859,Z7319,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3088 124),Z7587,(R u65 Z32 65)⟩,⟨Z920,(R (R (R Z3988 u8 8) u20 20) u72 72),Z920,Z920⟩,⟨(R u29 Z1505 29),Z4992,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R Z6574 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3317,(R Z7777 u99 99),Z244⟩,⟨Z1101,Z4332,Z1101,Z1101⟩,⟨(R (R Z1791 u33 33) u39 39),Z5267,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2549 113),(R Z6853 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z500,Z3538,Z500,Z500⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4752 u8 8) u20 20) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5721,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2773,Z7152,Z2773,Z2773⟩⟩,⟨⟨Z594,Z3735,Z594,Z594⟩,⟨Z1389,(R (R Z4833 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2246,(R Z6198 u99 99),Z2246,Z2246⟩,⟨Z2878,Z7377,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3121 29) 45),(R Z7634 u99 99),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R (R Z4028 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1557 29),Z5062,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2453 16),Z6642,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z294 u72 72),Z3353,Z7798,(R Z294 u72 72)⟩,⟨Z1131,Z4468,Z1131,Z1131⟩,⟨(R u34 Z1833 34),(R Z5341 u20 20),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2590 49),Z6887,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z528,Z3581,Z528,Z528⟩,⟨Z1249,(R (R Z4771 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u103 Z2059 103),Z5958,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2817,Z7208,Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3797,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R (R Z4855 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2275,Z6282,Z2275,Z2275⟩,⟨(R u113 Z2927 113),(R Z7503 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3242,Z7668,(R u65 Z116 65)⟩,⟨Z1017,Z4104,Z1017,Z1017⟩,⟨Z1604,Z5120,Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z6750,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3420,Z7821,(R u103 Z344 103)⟩,⟨Z1155,Z4576,Z1155,Z1155⟩,⟨Z1871,(R Z5386 u20 20),Z1871,Z1871⟩,⟨(R u124 Z2659 124),(R Z7003 u99 99),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z551,Z3633,Z551,Z551⟩,⟨Z1322,(R (R (R Z4792 u8 8) u20 20) u72 72),Z1322,Z1322⟩,⟨(R u34 Z2150 34),Z6022,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2841,Z7271,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z729 16),Z3842,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u124 Z1448 124),(R (R Z4889 u8 8) u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2313 109),Z6402,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7521,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3034 124),Z7550,(R u65 Z20 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z3886,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1486 93),(R Z4942 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6490,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z188 u72 72),Z3299,Z7721,(R Z188 u72 72)⟩,⟨Z1040,Z4240,Z1040,Z1040⟩,⟨(R u34 Z1727 34),Z5243,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2520 113),(R Z6830 u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,⟨Z1193,(R (R Z4737 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1973 u98 98),Z5611,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2731 u125 125),Z7087,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z575,Z3713,Z575,Z575⟩,⟨Z1360,(R (R Z4817 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨Z2866,Z7341,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3092 124),(R Z7603 u99 99),(R u1 Z37 1)⟩,⟨Z925,(R (R Z3996 u8 8) u72 72),Z925,Z925⟩,⟨(R u93 Z1528 93),Z5008,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R Z6590 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z257,Z3321,(R Z7781 u99 99),Z257⟩,⟨Z1109,Z4356,Z1109,Z1109⟩,⟨(R u34 Z1821 34),Z5294,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3547,Z504,Z504⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4756 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5739,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u126 Z2777 126),Z7165,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z601,Z3761,Z601,Z601⟩,⟨Z1395,(R (R Z4839 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2253,Z6214,Z2253,Z2253⟩,⟨Z2882,Z7390,Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z88,(R u126 (R Z3205 u125 125) 126),(R Z7652 u99 99),Z88⟩,⟨Z969,(R (R Z4034 u8 8) u72 72),Z969,Z969⟩,⟨(R u29 Z1568 29),Z5069,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2466,Z6658,Z2466,Z2466⟩⟩,⟨⟨Z298,Z3372,Z7802,Z298⟩,⟨Z1137,Z4500,Z1137,Z1137⟩,⟨Z1837,(R Z5353 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6918,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z536,Z3589,Z536,Z536⟩,⟨(R Z1253 u72 72),(R (R Z4775 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2082 u72 72),Z5978,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2821 103),(R Z7239 u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3813,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1425,(R (R Z4862 u8 8) u72 72),Z1425,Z1425⟩,⟨(R u124 Z2280 124),Z6354,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u113 Z2939 113),Z7507,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3260 u125 125),Z7676,(R u65 Z128 65)⟩,⟨Z1021,(R Z4126 u20 20),Z1021,Z1021⟩,⟨(R u16 Z1625 16),Z5138,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2499 49),Z6757,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z406,Z3428,Z7825,Z406⟩,⟨Z1167,Z4608,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5422,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2668 124),Z7010,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z559,Z3641,Z559,Z559⟩,⟨Z1335,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1335,Z1335⟩,⟨Z2159,Z6038,Z2159,Z2159⟩,⟨Z2846,Z7281,Z2846,Z2846⟩⟩,⟨⟨(R Z773 u80 80),Z3850,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1452 124),(R (R Z4897 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6422,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 Z2989 126),(R Z7534 u99 99),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3080 124),Z7555,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z3973 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),(R Z4947 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6510,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z192 u72 72),(R u126 (R u124 Z3303 124) 126),Z7731,(R Z192 u72 72)⟩,⟨(R u93 Z1070 93),(R Z4276 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5252,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2524 49),Z6835,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z488,Z3505,Z488,Z488⟩,⟨Z1198,(R (R Z4741 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u103 Z2006 103),Z5637,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2757,Z7093,Z2757,Z2757⟩⟩,⟨⟨Z579,Z3724,Z579,Z579⟩,⟨Z1369,(R (R Z4822 u8 8) u72 72),Z1369,Z1369⟩,⟨(R Z2237 u99 99),Z6142,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2870,Z7349,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3096 124),Z7611,(R u1 Z41 1)⟩,⟨Z931,(R (R Z4008 u8 8) u72 72),Z931,Z931⟩,⟨(R u93 Z1532 93),Z5015,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z6606,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3327,(R Z7788 u99 99),(R Z270 u8 8)⟩,⟨Z1117,Z4386,Z1117,Z1117⟩,⟨Z1825,(R Z5314 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z6864,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z509,Z3566,Z509,Z509⟩,⟨Z1232,(R (R Z4761 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z2783,Z7181,Z2783,Z2783⟩⟩,⟨⟨Z611,Z3765,Z611,Z611⟩,⟨Z1403,(R (R Z4844 u8 8) u72 72),Z1403,Z1403⟩,⟨(R Z2265 u60 60),Z6246,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2886,Z7493,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 (R Z3209 u125 125) 126),(R Z7658 u99 99),(R u1 Z92 1)⟩,⟨Z979,Z4052,Z979,Z979⟩,⟨(R u93 Z1582 93),(R Z5079 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2475,Z6678,Z2475,Z2475⟩⟩,⟨⟨(R Z321 u8 8),Z3380,Z7807,(R Z321 u8 8)⟩,⟨Z1142,Z4532,Z1142,Z1142⟩,⟨Z1863,(R Z5366 u20 20),Z1863,Z1863⟩,⟨(R Z2626 u99 99),Z6951,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z542,Z3596,Z542,Z542⟩,⟨(R u93 Z1286 93),(R (R Z4780 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5998,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z7246,Z2828,Z2828⟩⟩,⟨⟨Z714,Z3820,Z714,Z714⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z4869 u8 8) u72 72),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2285 124),(R Z6367 u99 99),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7511,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3272,(R Z7698 u99 99),(R Z163 u8 8)⟩,⟨Z1025,Z4140,Z1025,Z1025⟩,⟨Z1647,Z5158,Z1647,Z1647⟩,⟨(R u113 Z2508 113),Z6762,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3455,Z7831,(R u65 Z441 65)⟩,⟨Z1175,Z4660,Z1175,Z1175⟩,⟨(R u34 Z1925 34),Z5464,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2673,Z7016,Z2673,Z2673⟩⟩,⟨⟨Z563,Z3647,Z563,Z563⟩,⟨Z1345,(R (R Z4802 u8 8) u72 72),Z1345,Z1345⟩,⟨(R Z2183 u98 98),Z6058,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2851,Z7309,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z780 16),Z3856,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1456,Z4910,Z1456,Z1456⟩,⟨(R u109 Z2324 109),Z6438,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3011,(R Z7538 u99 99),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3084 124),Z7567,(R u65 Z28 65)⟩,⟨Z901,(R (R Z3980 u8 8) u72 72),Z901,Z901⟩,⟨(R (R u93 Z1499 93) u125 125),Z4969,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),Z6529,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3307 124),(R Z7773 u99 99),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),(R Z4296 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5259,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2529 49),(R Z6848 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z496,Z3530,Z496,Z496⟩,⟨Z1203,(R (R Z4746 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z5694,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2768 126),(R Z7138 u99 99),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u16 Z583 16),Z3729,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1382,(R (R Z4828 u8 8) u72 72),Z1382,Z1382⟩,⟨(R Z2241 u99 99),Z6158,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2874,(R Z7364 u99 99),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u124 Z3101 124),Z7616,(R u34 (R u1 Z45 1) 34)⟩,⟨Z936,(R (R Z4016 u8 8) u72 72),Z936,Z936⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5042,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2435,Z6626,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3337,(R Z7793 u99 99),Z290⟩,⟨Z1121,Z4428,Z1121,Z1121⟩,⟨(R u34 Z1829 34),(R Z5320 u20 20),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2586 49),Z6868,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z513,Z3574,Z513,Z513⟩,⟨Z1240,(R (R Z4767 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R Z2055 u8 8) u39 39),Z5807,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),Z7203,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z616 u80 80),Z3774,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,(R (R Z4850 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2269,Z6266,Z2269,Z2269⟩,⟨Z2892,Z7497,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3233,Z7662,(R u1 Z102 1)⟩,⟨Z985,Z4088,Z985,Z985⟩,⟨(R u93 Z1592 93),Z5098,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2484 u80 80),Z6690,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z340,Z3386,Z7816,Z340⟩,⟨Z1147,Z4553,Z1147,Z1147⟩,⟨(R (R Z1867 u98 98) u99 99),(R Z5376 u20 20),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R Z2651 u20 20),Z6975,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z546,Z3618,Z546,Z546⟩,⟨Z1307,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1307,Z1307⟩,⟨Z2133,Z6006,Z2133,Z2133⟩,⟨(R u103 Z2832 103),(R Z7259 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z720 u80 80),Z3825,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1444,(R (R Z4875 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z6386,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7516,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u126 (R u124 Z3291 124) 126),(R Z7704 u99 99),(R (R Z167 u8 8) u20 20)⟩,⟨Z1030,Z4164,Z1030,Z1030⟩,⟨(R Z1655 u80 80),(R Z5198 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6773,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3471,Z7846,Z459⟩,⟨Z1180,Z4692,Z1180,Z1180⟩,⟨Z1948,Z5526,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z7025,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,Z3677,Z567,Z567⟩,⟨Z1350,(R (R Z4807 u8 8) u72 72),Z1350,Z1350⟩,⟨(R Z2187 u98 98),Z6078,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2855,Z7314,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z787 16),Z3868,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1469 29),Z4923,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6462,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3023 u60 60),Z7542,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36572 ok36572)
