import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s17170 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9371810776238875213870) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 8707655911099364409352) (lf 1417261) (lf 1417261)) (lf 778323) (lf 3285391)) (node (node (lf 9887797112474035109892) (lf 786504) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 8560118003799113007142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638241477) (lf 98966986031156)) (node (node (lf 30238650343447) (lf 792718756098211854) (lf 30238650343447) (lf 30238650343447)) (lf 1548443) (lf 17114783975) (lf 6346391615862070296604)) (node (node (lf 8191210140077751713934) (lf 1062946279485440048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630403) (lf 3260687) (lf 7895990176750040891422))) (node (node (node (lf 1089541) (lf 7822284277342989189172) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 8707908114877520871436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728667) (lf 3506559)) (node (node (lf 10671480967) (lf 139646433362016) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 8707746005082144538672) (lf 1499191) (lf 1499191)) (lf 15638257863) (lf 1597552)) (node (node (lf 100615985488007) (lf 1130512368053829652) (lf 100615985488007) (lf 100615985488007)) (lf 4362575901) (lf 2007225) (lf 783712101901647900)) (node (node (lf 1400995) (lf 1130531062973005892) (lf 1400995) (lf 1400995)) (lf 15503777927) (lf 3457327) (lf 86867861667870))) (node (node (node (lf 1105927) (lf 864791190456238134) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 8707655918795945803798) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8523604055) (lf 783715955829489692)) (node (node (lf 96766553849992) (lf 828747552714588168) (lf 96766553849992) (lf 96766553849992)) (node (lf 9076653869361651925158) (lf 9445624779629170049080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129722466349) (lf 774702705234247704)) (node (node (lf 3825410069) (lf 1130494776941264932) (lf 3825410069) (lf 3825410069)) (lf 4228309023) (lf 115457101795695841518534718) (lf 819740900531290140)) (node (node (lf 819750800901554310) (lf 1130533264412213352) (lf 819750800901554310) (lf 819750800901554310)) (lf 1958087) (lf 3506497) (lf 95669054717996))) (node (node (node (lf 13356032135) (lf 1144019866924712000) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 8560081973902582349860) (lf 7583703087) (lf 7583703087)) (lf 1925351) (lf 13087522846)) (node (node (lf 117108525670547) (lf 1153006725885853704) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 9076870070726705397868) (lf 12416639157) (lf 12416639157)) (lf 13577312605488510992432) (lf 100065759117336)) (node (node (lf 1269899) (lf 882796794684669990) (lf 1269899) (lf 1269899)) (lf 4362543153) (lf 3293443) (lf 116558702215196)) (node (node (lf 3288637449) (lf 6789140484234552836104) (lf 3288637449) (lf 3288637449)) (lf 16443416773) (lf 3424599) (lf 963864884700430380)))) (node (node (node (node (lf 1138821) (lf 1144009971320029230) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 8560117987306438590472) (lf 59926403915789) (lf 59926403915789)) (lf 1007691) (lf 3228023)) (node (node (lf 95118293049483) (lf 14362001484) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 9445561719338782097446) (lf 64324987297813) (lf 64324987297813)) (lf 16443547845) (lf 12886237248)) (node (node (lf 47832447049751) (lf 891797947900542990) (lf 47832447049751) (lf 47832447049751)) (lf 1564827) (lf 9372058511608756486326) (lf 711654509474201628)) (node (node (lf 4362330137) (lf 1107982275759226928) (lf 4362330137) (lf 4362330137)) (lf 46734412161093) (lf 3490077) (lf 7896017198347805163550))) (node (node (node (lf 4630618117) (lf 105565196386356) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 8707908115977032499214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810525) (lf 878288798956634136)) (node (node (lf 1433743) (lf 1130480481410842632) (lf 1433743) (lf 1433743)) (node (lf 65424633258023) (lf 9445624775231123537968) (lf 65424633258023) (lf 65424633258023)) (lf 16040911015) (lf 6346382606463792283672)) (node (node (lf 7895918115861830975622) (lf 1071941933398343700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953559221) (lf 1908921) (lf 783712103512260636)) (node (node (lf 88255274414894044026257412) (lf 1130534361507938372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 57729259986953) (lf 3424567) (lf 116558836432926))) (node (node (node (lf 4764803079) (lf 954863183003811894) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 8560181045397803286550) (lf 131403519221927) (lf 131403519221927)) (lf 14967038111) (lf 89620667432988)) (node (node (lf 12013707411) (lf 891797947497889800) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 9076861034940148318264) (lf 35737953558581) (lf 35737953558581)) (lf 15906668716) (lf 7822203197156533583896)) (node (node (lf 10268893333) (lf 882795697320525860) (lf 10268893333) (lf 10268893333)) (lf 8523341855) (lf 9445881521099197104318) (lf 7822284264148849655836)) (node (node (lf 8486322024707295297670) (lf 1130537662458789992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040681615) (lf 3227973) (lf 819749696624312364))) (node (node (node (lf 4899151881) (lf 9371900858127027437632) (lf 4899151881) (lf 4899151881)) (node (lf 62126769446957) (lf 8707691955289546227748) (lf 62126769446957) (lf 62126769446957)) (lf 1990891) (lf 864785697394393132)) (node (node (lf 99516071190661) (lf 747682759690207244) (lf 99516071190661) (lf 99516071190661)) (lf 106115288703129) (lf 7986913395) (lf 10201137176)) (node (node (lf 846763051944411276) (lf 1044926383417786406) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557171377) (lf 3547567) (lf 9371909845535072895004)) (node (node (lf 7046733833) (lf 9445471630853560107016) (lf 7046733833) (lf 7046733833)) (lf 1761367) (lf 3375457) (lf 139649520484396)))) (node (node (node (node (lf 1138823) (lf 117659421818926) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 8560172030501967134728) (lf 97318390292645) (lf 97318390292645)) (lf 1810635) (lf 3187075)) (node (node (lf 95118293049477) (lf 14227865684) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 9445777892120896274470) (lf 101716973625493) (lf 101716973625493)) (lf 7449944167) (lf 7516815395)) (node (node (lf 118207768879251) (lf 1062934733740933134) (lf 118207768879251) (lf 118207768879251)) (lf 2056371) (lf 17249001657) (lf 774704902915325980)) (node (node (lf 6509797401) (lf 891813891691561016) (lf 6509797401) (lf 6509797401)) (lf 116561454579844) (lf 3211559) (lf 819742000042917918))) (node (node (node (lf 13221568645) (lf 9371900851529957670964) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 6125057704176870785044) (lf 61026184060967) (lf 61026184060967)) (lf 6241820749) (lf 810737553325326360)) (node (node (lf 11879440525) (lf 1130484879457419272) (lf 11879440525) (lf 11879440525)) (node (lf 93696104730989123407855638) (lf 9445795912016963928112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1908841) (lf 702645112269930520)) (node (node (lf 7896026205551422750854) (lf 792718756635082774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058205) (lf 2056435) (lf 7822230220953321111580)) (node (node (lf 810742502000967812) (lf 1153059506470518852) (lf 810742502000967812) (lf 810742502000967812)) (lf 59928551710733) (lf 3440955) (lf 9371909846634584522782))) (node (node (node (lf 10134560903) (lf 1144014369366736950) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 6494001601647080685604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1585337444088922204) (lf 13087506460)) (node (node (lf 29138736029715) (lf 1062934733338279944) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953558553) (lf 9076861041537218084932) (lf 35737953558553) (lf 35737953558553)) (lf 17114718439) (lf 6715425574329711493144)) (node (node (lf 10268876937) (lf 1062939682415673380) (lf 10268876937) (lf 10268876937)) (lf 17114341567) (lf 70927023743041) (lf 105563585773596)) (node (node (lf 7046750245) (lf 1108015261108060268) (lf 7046750245) (lf 7046750245)) (lf 14430134419) (lf 3227975) (lf 105564659515436))) (node (node (node (lf 83572078723204) (lf 9371909865326282195008) (lf 83572078723204) (lf 83572078723204)) (node (lf 12953460911) (lf 9445777891021384646692) (lf 12953460911) (lf 12953460911)) (lf 1990819) (lf 94568939651116)) (node (node (lf 117110136348821) (lf 891797947766325260) (lf 117110136348821) (lf 117110136348821)) (lf 864792845495992472) (lf 16443662517) (lf 954846691403137048)) (node (node (lf 8117414155484147122316) (lf 1098969578946330662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9445602264933595545776) (lf 3178765) (lf 1144000075715706908)) (node (node (lf 7046897673) (lf 8560036922513145774088) (lf 7046897673) (lf 7046897673)) (lf 14430036119) (lf 3514795) (lf 819750794525327406)))) (node (node (node (node (lf 1597579) (lf 11677859886) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 9076842994153359736840) (lf 130304007577765) (lf 130304007577765)) (lf 2056415) (lf 3383707)) (node (node (lf 1215988393071165446) (lf 14362083414) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 8707691961886615994416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7449927751) (lf 13087146080)) (node (node (lf 100615582834823) (lf 747682760227078164) (lf 100615582834823) (lf 100615582834823)) (lf 9224227824150015983770) (lf 17248985321) (lf 94568469331996)) (node (node (lf 303139) (lf 1062950677531951160) (lf 303139) (lf 303139)) (lf 12027664485213765386246) (lf 3391789) (lf 864777996316704798))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 9445795896623801139220) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1826911) (lf 13087473688)) (node (node (lf 1450127) (lf 747682759421771784) (lf 1450127) (lf 1450127)) (node (lf 101717107859607) (lf 8560172056890246201400) (lf 101717107859607) (lf 101717107859607)) (lf 7449976939) (lf 7084261376612771282968)) (node (node (lf 1677910025) (lf 1044920335768289302) (lf 1677910025) (lf 1677910025)) (lf 4362592303) (lf 115457138711704186634747998) (lf 7084369465202851627036)) (node (node (lf 8412526040113556504708) (lf 1130534361642156102) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12249124504285601153036) (lf 3350935) (lf 139648580960286))) (node (node (node (lf 11208351879) (lf 1144019866924679232) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 9445480653445977653284) (lf 3288719405) (lf 3288719405)) (lf 1925349) (lf 878307491057238046)) (node (node (lf 46732801187861) (lf 1098963530357309448) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 9445795924111591833670) (lf 3825639449) (lf 3825639449)) (lf 62129856946281) (lf 9371756720948718764056)) (node (node (lf 253979) (lf 1130500274633703462) (lf 253979) (lf 253979)) (lf 12819226783) (lf 17249059008) (lf 963856087936237596)) (node (node (lf 3825524745) (lf 8559964864919107715080) (lf 3825524745) (lf 3825524745)) (lf 12544308438262509879364) (lf 3490125) (lf 954857684640301100))) (node (node (node (lf 7453250302387237781643) (lf 12885819456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 8560081975002093977638) (lf 3691421747) (lf 3691421747)) (lf 7852564549) (lf 864786796906020910)) (node (node (lf 7822230218758660702340) (lf 1062934733606715404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 94905178124558540946620442) (lf 2023543) (lf 10201333784)) (node (node (lf 855771350710796430) (lf 891809493645049904) (lf 855771350710796430) (lf 855771350710796430)) (lf 1153027620096901296) (lf 3293453) (lf 774706003769131038)) (node (node (lf 11611234443) (lf 6789194527430081380360) (lf 11611234443) (lf 11611234443)) (lf 1761433) (lf 3309923) (lf 7822284274044454305838))))) (node (node (node (node (node (lf 286731) (lf 95662612480046) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 9445525674049088651272) (lf 26941055082509) (lf 26941055082509)) (lf 778315) (lf 3375473)) (node (node (lf 9887797121270128132100) (lf 917576) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 8707691956389057855526) (lf 1482805) (lf 1482805)) (lf 15638241445) (lf 12080930868)) (node (node (lf 47830836387863) (lf 1130500273023090702) (lf 47830836387863) (lf 47830836387863)) (lf 2056381) (lf 17114783959) (lf 6420178592157042720796)) (node (node (lf 2080612377) (lf 1071953478740197424) (lf 2080612377) (lf 2080612377)) (lf 1663171) (lf 3277079) (lf 783713203023888414))) (node (node (node (lf 872488965) (lf 7896071253637961613364) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 9076861010750892507148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2056395) (lf 3539327)) (node (node (lf 1171591) (lf 17046683744) (lf 1171591) (lf 1171591)) (node (lf 65424767508531) (lf 9445615768031868780592) (lf 65424767508531) (lf 65424767508531)) (lf 15638257831) (lf 17046986878)) (node (node (lf 118208171532423) (lf 1044920335634071572) (lf 118208171532423) (lf 118208171532423)) (lf 4094074925) (lf 2105577) (lf 783712102170083356)) (node (node (lf 1466531) (lf 1062957274601717828) (lf 1466531) (lf 1466531)) (lf 1035945575395639430) (lf 3391797) (lf 86868935409694))) (node (node (node (lf 1006706695) (lf 864791191529979958) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510375) (lf 9445525681745670045718) (lf 97318524510375) (lf 97318524510375)) (lf 8523603999) (lf 878297595318222876)) (node (node (lf 1204243) (lf 1130504670667014152) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8707908139066776682552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906717924) (lf 94568200896536)) (node (node (lf 10330428896601853558792) (lf 792723704772952100) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8523341879) (lf 9445881521099734106334) (lf 100066027552796)) (node (node (lf 1035927981531652258) (lf 1071984265065775208) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1630351) (lf 3522881) (lf 7822230229749414133804))) (node (node (node (lf 7305658333200028598407) (lf 7896161332227578953792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 8707655926492527198244) (lf 62126769446959) (lf 62126769446959)) (lf 1990887) (lf 1144021518340046878)) (node (node (lf 86321931657349) (lf 1153059502443986952) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 9076897092324469669996) (lf 106115288719513) (lf 106115288719513)) (lf 13577380161132323242032) (lf 864774697781821464)) (node (node (lf 1286173) (lf 1130511269750145062) (lf 1286173) (lf 1286173)) (lf 70922862534705) (lf 3326211) (lf 9371900838335818137628)) (node (node (lf 7046832165) (lf 7231862342004387381256) (lf 7046832165) (lf 7046832165)) (lf 14295802005) (lf 3490135) (lf 94565516967980)))) (node (node (node (node (lf 1204357) (lf 11677564974) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 8707691939896383438856) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 104576584825608356753915930) (lf 3252619)) (node (node (lf 10537246853) (lf 786508) (lf 10537246853) (lf 10537246853)) (node (lf 93089501971846011145191444) (lf 8707745999584586399782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16443547813) (lf 13087801408)) (node (node (lf 84023517546408279848181766) (lf 1130512367651176462) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 2056383) (lf 17249001717) (lf 711654510547943452)) (node (node (lf 6509813785) (lf 1153018272033013808) (lf 6509813785) (lf 6509813785)) (lf 97926681079912863791333380) (lf 3359007) (lf 810734801861902366))) (node (node (node (lf 9463472261) (lf 954862082686812212) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 9076861011850404134926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510321749) (lf 774708756306296856)) (node (node (lf 10671480971) (lf 698136016694919176) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 8707908134668730171440) (lf 65424633159703) (lf 65424633159703)) (lf 16577781959) (lf 7084252369413516525592)) (node (node (lf 7896026205551489900690) (lf 738675561106538518) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12953559213) (lf 1153056760913526968) (lf 95667980976156)) (node (node (lf 99517413499013) (lf 1098986071620747332) (lf 99517413499013) (lf 99517413499013)) (lf 57729259970569) (lf 3473719) (lf 963857188119035934))) (node (node (node (lf 1543626759) (lf 963870382258569270) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 8707908120375079010326) (lf 131403384971407) (lf 131403384971407)) (lf 2089183) (lf 107212853477404)) (node (node (lf 12013723795) (lf 1130512367248523272) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 9445795916415010439224) (lf 3825655861) (lf 3825655861)) (lf 1957999) (lf 783709904489005080)) (node (node (lf 10268893321) (lf 891802896575283236) (lf 10268893321) (lf 10268893321)) (lf 12953575607) (lf 9408965512754617893054) (lf 7896071240443822080028)) (node (node (lf 3288653861) (lf 1130538761970434152) (lf 3288653861) (lf 3288653861)) (lf 1071978770662473870) (lf 3342661) (lf 7822284272944942678060))) (node (node (node (lf 9740205143286557491204) (lf 963875879816708160) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583834161) (lf 8781478931584518651940) (lf 7583834161) (lf 7583834161)) (lf 1925315) (lf 94568939356204)) (node (node (lf 117110136316053) (lf 792718755963994124) (lf 117110136316053) (lf 117110136316053)) (lf 12953526453) (lf 16577880275) (lf 954846689524023320)) (node (node (lf 990878240020267148) (lf 1130531060959739942) (lf 990878240020267148) (lf 990878240020267148)) (lf 141300197728441) (lf 3178761) (lf 85769423945756)) (node (node (lf 3825606665) (lf 6494001586253917896712) (lf 3825606665) (lf 3825606665)) (lf 65426780905495) (lf 3408225) (lf 810743595270570030)))) (node (node (node (node (lf 1204359) (lf 95665028595758) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 9445615746041636225032) (lf 97318390292621) (lf 97318390292621)) (lf 2056413) (lf 3219847)) (node (node (lf 774704907278172292) (lf 14227996756) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 9076861025044543668262) (lf 134702591025317) (lf 134702591025317)) (lf 7047274567) (lf 1335372)) (node (node (lf 87421443301511) (lf 1130534357884059662) (lf 87421443301511) (lf 87421443301511)) (lf 1400987) (lf 2023657) (lf 7822194192156302082076)) (node (node (lf 6510092317) (lf 1130512370469748792) (lf 6510092317) (lf 6510092317)) (lf 125357547602052) (lf 3227943) (lf 100066161770526))) (node (node (node (lf 10000375941) (lf 963869282746941492) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 6493992585651732906004) (lf 61026184060943) (lf 61026184060943)) (lf 6241820701) (lf 89620398997528)) (node (node (lf 1171597) (lf 698140414741495816) (lf 1171597) (lf 1171597)) (node (lf 93696104730988573316399126) (lf 9445804919216218685488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7047274569) (lf 85772107743256)) (node (node (lf 1253401) (lf 882790749182656534) (lf 1253401) (lf 1253401)) (lf 12684992669) (lf 2056427) (lf 7896017197248293535772)) (node (node (lf 1026919682631049378) (lf 1044943975603830854) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 59928551661581) (lf 3473723) (lf 86868935573534))) (node (node (node (lf 11208302727) (lf 12214730806) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 6789149506826970382372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 843811) (lf 1144021518205829148)) (node (node (lf 29139004465171) (lf 1130533257969762312) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655833) (lf 9445795923012080205892) (lf 3825655833) (lf 3825655833)) (lf 16040911023) (lf 810731502253277208)) (node (node (lf 12416393353) (lf 1062939680268189732) (lf 12416393353) (lf 12416393353)) (lf 12819292335) (lf 70927023611969) (lf 9371810766343270563868)) (node (node (lf 3825606695) (lf 1130538762238869612) (lf 3825606695) (lf 3825606695)) (lf 8929188018558074372242) (lf 3342663) (lf 9371810775139363586092))) (node (node (node (lf 1006739467) (lf 105560633245760) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 9076861023945032040484) (lf 12953460909) (lf 12953460909)) (lf 8929278100447367282850) (lf 107213927350316)) (node (node (lf 6641530511650192507012) (lf 1130512367516958732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516147) (lf 16443547829) (lf 116558433779736)) (node (node (lf 1302559) (lf 828759098861748272) (lf 1302559) (lf 1302559)) (lf 1153027620231151800) (lf 3195149) (lf 139648446742556)) (node (node (lf 1400875) (lf 8707610875103090622472) (lf 1400875) (lf 1400875)) (lf 9076798001593970114710) (lf 3539297) (lf 7896026214343152943150)))) (node (node (node (node (lf 1335443) (lf 139649654702126) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 9445777875628221857800) (lf 103915728511117) (lf 103915728511117)) (lf 1826971) (lf 3408255)) (node (node (lf 1215997189164187654) (lf 14362214486) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 9445561724836340236336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7986798663) (lf 1335392)) (node (node (lf 100615985488019) (lf 792718756500865044) (lf 100615985488019) (lf 100615985488019)) (lf 1548349) (lf 2105589) (lf 9371720694350722990108)) (node (node (lf 319523) (lf 891820488761327684) (lf 319523) (lf 319523)) (lf 12027736542807803314182) (lf 3506477) (lf 105563719991326))) (node (node (node (lf 13221666949) (lf 864791189114060854) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 6493992586751244533782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510338135) (lf 878288799225069596)) (node (node (lf 1155209) (lf 1130494775062216712) (lf 1155209) (lf 1155209)) (node (lf 135802102669479) (lf 8707746009480191049784) (lf 135802102669479) (lf 135802102669479)) (lf 16040960235) (lf 711652310450946072)) (node (node (lf 3825410071) (lf 1130531059885998102) (lf 3825410071) (lf 3825410071)) (lf 4362592287) (lf 115457138711704186634747966) (lf 819740899189112860)) (node (node (lf 1368103) (lf 1130538759688732742) (lf 1368103) (lf 1368103)) (lf 12249124504285601103884) (lf 3375425) (lf 783720897994670124))) (node (node (node (lf 13355835527) (lf 954868679756578880) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 6789194542823244169252) (lf 35737416622125) (lf 35737416622125)) (lf 1990885) (lf 107212987695134)) (node (node (lf 86321931657363) (lf 1130537656016338952) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 8781713156148537688168) (lf 4362543129) (lf 4362543129)) (lf 70926084202605) (lf 819738700165857304)) (node (node (lf 1286299) (lf 828753601303609382) (lf 1286299) (lf 1286299)) (lf 17114325167) (lf 3162371) (lf 1144000075715411996)) (node (node (lf 7046897703) (lf 9445408580458776805384) (lf 7046897703) (lf 7046897703)) (lf 12544200348022960848916) (lf 3375445) (lf 94565516804140))) (node (node (node (lf 1155085) (lf 1144019866925006912) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 8707655927592038826022) (lf 12282405043) (lf 12282405043)) (lf 6778560549) (lf 954870335063883822)) (node (node (lf 7822230220957683957892) (lf 1071941932861472780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564861) (lf 69826975031351) (lf 10201464856)) (node (node (lf 999886538786652302) (lf 1130512369932877872) (lf 999886538786652302) (lf 999886538786652302)) (lf 565315) (lf 3162383) (lf 774706004842872862)) (node (node (lf 15772000427) (lf 7231916385199915925512) (lf 15772000427) (lf 15772000427)) (lf 1745049) (lf 3342691) (lf 7896071250339426730030))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95663954657326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 7231952413996934955016) (lf 59926672416805) (lf 59926672416805)) (lf 778267) (lf 3457393)) (node (node (lf 10537246859) (lf 17046683720) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 8781478932684030279718) (lf 64324987412517) (lf 64324987412517)) (lf 15906676933) (lf 12215148598)) (node (node (lf 47832447000599) (lf 882790748645785614) (lf 47832447000599) (lf 47832447000599)) (lf 1564851) (lf 17114783927) (lf 7084261378811794538524)) (node (node (lf 4362330141) (lf 1130534360165761072) (lf 4362330141) (lf 4362330141)) (lf 1728707) (lf 3375385) (lf 783713204097630238))) (node (node (node (lf 4630585349) (lf 864790090944610356) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 7231871352502177021966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1663131) (lf 878287699444989976)) (node (node (lf 11745353871) (lf 17046683760) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 8560181059691454447664) (lf 65424767508519) (lf 65424767508519)) (lf 16577847527) (lf 17047249022)) (node (node (lf 118209782145159) (lf 1130531059751780372) (lf 118209782145159) (lf 118209782145159)) (lf 4094074909) (lf 17248886969) (lf 7822203199355556839452)) (node (node (lf 1351717) (lf 1130533261996294212) (lf 1351717) (lf 1351717)) (lf 57729259987013) (lf 3359031) (lf 10603823134))) (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155303) (lf 8707691947592964833302) (lf 105015240155303) (lf 105015240155303)) (lf 1827031) (lf 810737553593761820)) (node (node (lf 1543675923) (lf 882790748243132424) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8781695115361749106744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 130307833233580) (lf 9371720692151699734552)) (node (node (lf 84122774184073) (lf 1130500274499485732) (lf 84122774184073) (lf 84122774184073)) (lf 4228243487) (lf 9445881521099734106302) (lf 9371765730346996776988)) (node (node (lf 1035923583015338118) (lf 1130534363923857512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1958111) (lf 3547567) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 954868681635692608) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 9445525689442251440164) (lf 4362477613) (lf 4362477613)) (lf 1892547) (lf 783720904101576748)) (node (node (lf 99516339658901) (lf 698139315498287116) (lf 99516339658901) (lf 99516339658901)) (lf 12953526455) (lf 13577380161132323209264) (lf 105563317338136)) (node (node (lf 1946329101) (lf 891803996086911014) (lf 1946329101) (lf 1946329101)) (lf 8657575993) (lf 3449251) (lf 963856089681149980)) (node (node (lf 3825508361) (lf 8560027915313891016712) (lf 3825508361) (lf 3825508361)) (lf 16443416725) (lf 3359067) (lf 11543511084)))) (node (node (node (node (lf 1335429) (lf 954858784957300782) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 8781478916191355863048) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1827037) (lf 3277175)) (node (node (lf 11610988677) (lf 917580) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740197) (lf 8707908129171172032550) (lf 101716973740197) (lf 101716973740197)) (lf 15369543845) (lf 1597512)) (node (node (lf 87421443301523) (lf 1044920335231418382) (lf 87421443301523) (lf 87421443301523)) (lf 1466539) (lf 17249001705) (lf 86871887822876)) (node (node (lf 6510092319) (lf 882806692436803640) (lf 6510092319) (lf 6510092319)) (lf 97926681115941660810297348) (lf 3277089) (lf 98966650126366))) (node (node (node (lf 10000343173) (lf 98963563315252) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 9445795893325266255886) (lf 1433647) (lf 1433647)) (lf 6510321741) (lf 783715955561054232)) (node (node (lf 10671480967) (lf 1130481580922486792) (lf 10671480967) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 9445777897618454413360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16577781927) (lf 702645109854011416)) (node (node (lf 7896026202252887867526) (lf 747682760361295894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953559197) (lf 1040507) (lf 9371729701549977747484)) (node (node (lf 125906229502117) (lf 1130537660042870852) (lf 125906229502117) (lf 125906229502117)) (lf 1477237857281687620) (lf 3359035) (lf 963857189192777758))) (node (node (node (lf 4764852231) (lf 100063075106870) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 9076861016248450646038) (lf 131403384938639) (lf 131403384938639)) (lf 1826975) (lf 107212853608476)) (node (node (lf 7748434236364146507923) (lf 1044920334828765192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 9445624786226239815748) (lf 31339772813337) (lf 31339772813337)) (lf 69826572574767) (lf 95667712540696)) (node (node (lf 12416393367) (lf 1044925283906158628) (lf 12416393367) (lf 12416393367)) (lf 12953575599) (lf 2105473) (lf 864776896805077020)) (node (node (lf 3825524773) (lf 1153059508886437992) (lf 3825524773) (lf 3825524773)) (lf 5839167571) (lf 3162439) (lf 7896071249239915102252))) (node (node (node (lf 10268778631) (lf 963875880890449984) (lf 10268778631) (lf 10268778631)) (node (lf 106114751783085) (lf 9445561718239270469668) (lf 106114751783085) (lf 106114751783085)) (lf 1925283) (lf 107213927055404)) (node (node (lf 99516339626117) (lf 828747552983023628) (lf 99516339626117) (lf 99516339626117)) (lf 12416622745) (lf 16577880243) (lf 10201169944)) (node (node (lf 990895282651873428) (lf 1062940781927301158) (lf 990895282651873428) (lf 990895282651873428)) (lf 141300197695665) (lf 3211529) (lf 10469769244)) (node (node (lf 7046897713) (lf 6789149491433807593480) (lf 7046897713) (lf 7046897713)) (lf 12618104422856248672278) (lf 3473761) (lf 98967723868206)))) (node (node (node (node (lf 1335431) (lf 11677728814) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 9445624753240890982408) (lf 103915728511141) (lf 103915728511141)) (lf 1810587) (lf 3416479)) (node (node (lf 1171471) (lf 139652204838996) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 9445795906519405789222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7047274535) (lf 1597516)) (node (node (lf 100615985504407) (lf 1130538755930636302) (lf 100615985504407) (lf 100615985504407)) (lf 2056363) (lf 16577798329) (lf 7895981168451274506268)) (node (node (lf 6510092313) (lf 1044936279022436408) (lf 6510092313) (lf 6510092313)) (lf 1026937276495052932) (lf 3326247) (lf 864777994974527518))) (node (node (node (lf 11074117765) (lf 12080382004) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 8560027921910960783380) (lf 61026049810447) (lf 61026049810447)) (lf 14832803997) (lf 107212585041944)) (node (node (lf 11879440521) (lf 1130485978969063432) (lf 11879440521) (lf 11879440521)) (node (lf 101717107957927) (lf 9445840948013237714992) (lf 101717107957927) (lf 101717107957927)) (lf 7584161865) (lf 6346391613663047041048)) (node (node (lf 1677910037) (lf 1130511268676403222) (lf 1677910037) (lf 1677910037)) (lf 1564735) (lf 2089087) (lf 810733702350274588)) (node (node (lf 1026915284114751620) (lf 1130531063107223622) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12249124504285601153092) (lf 3506491) (lf 10603986974))) (node (node (node (lf 13355786375) (lf 139650191573046) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 8560036937906308562980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 106994141370981130044981282) (lf 774708756708950046)) (node (node (lf 29139004497941) (lf 1071941932593037320) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 9445777909713082318918) (lf 4362543157) (lf 4362543157)) (lf 17114718383) (lf 810731503327019032)) (node (node (lf 828746454143238280) (lf 1071946881670430756) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819292319) (lf 70926084087873) (lf 10469572636)) (node (node (lf 3288653833) (lf 6051198663690790535176) (lf 3288653833) (lf 3288653833)) (lf 1744981) (lf 3457353) (lf 94563100852268))) (node (node (node (lf 13624254603) (lf 12885688384) (lf 13624254603) (lf 13624254603)) (node (lf 105564995961004) (lf 9445795905419894161444) (lf 105564995961004) (lf 105564995961004)) (lf 7047258181) (lf 11544059948)) (node (node (lf 7822122132367603810436) (lf 1044920335097200652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 516139) (lf 16443416757) (lf 963853889584152600)) (node (node (lf 2080563215) (lf 882802294390292528) (lf 2080563215) (lf 2080563215)) (lf 1153027620231151792) (lf 3244301) (lf 6420241643651337650206)) (node (node (lf 3154485291) (lf 9076545756577952743432) (lf 3154485291) (lf 3154485291)) (lf 1761493) (lf 3195235) (lf 819750796135940142)))) (node (node (node (node (lf 1597587) (lf 819754094670823476) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 9076861008551869251592) (lf 103915460010125) (lf 103915460010125)) (lf 1728715) (lf 3441023)) (node (node (lf 1215997190170861574) (lf 139652339056726) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857884217955877012) (lf 7305793455477668479024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16040927463) (lf 1597536)) (node (node (lf 118208171532435) (lf 882790749048438804) (lf 118208171532435) (lf 118208171532435)) (lf 4362575925) (lf 2007273) (lf 6715398554930970476572)) (node (node (lf 1351843) (lf 1130512371275055172) (lf 1351843) (lf 1351843)) (lf 98531217821732469624815622) (lf 3359023) (lf 10603790366))) (node (node (node (lf 13221798021) (lf 7822284278442500816950) (lf 13221798021) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 8707601875600417259542) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 8523620447) (lf 774708756574732316)) (node (node (lf 1450125) (lf 792718755695558664) (lf 1450125) (lf 1450125)) (node (lf 135802102669463) (lf 9445615772429915291704) (lf 135802102669463) (lf 135802102669463)) (lf 16040943787) (lf 86871619387416)) (node (node (lf 31337759301641) (lf 1062934734277804054) (lf 31337759301641) (lf 31337759301641)) (lf 8523358271) (lf 115457138711704186634616894) (lf 7822239228152575868956)) (node (node (lf 3691372583) (lf 1153059506604736582) (lf 3691372583) (lf 3691372583)) (lf 1663175) (lf 3408193) (lf 783720899605282860))) (node (node (node (lf 11208417415) (lf 963875879145537600) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688749) (lf 7231916400593078714404) (lf 62125695688749) (lf 62125695688749)) (lf 1876163) (lf 107212987826206)) (node (node (lf 99516071190675) (lf 1107970729612066824) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 9076861061328427384936) (lf 106115288719541) (lf 106115288719541)) (lf 62129856946225) (lf 819738701508034584)) (node (node (lf 1302683) (lf 828753599156125734) (lf 1302683) (lf 1302683)) (lf 17114325151) (lf 3195139) (lf 7896161312436369653788)) (node (node (lf 7046750217) (lf 6125057697579801018376) (lf 7046750217) (lf 7046750217)) (lf 14295916741) (lf 3391829) (lf 11543347244))) (node (node (node (lf 42334217805837) (lf 139650862661696) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 9076590809066900946982) (lf 12148170899) (lf 12148170899)) (lf 15906709733) (lf 95668451147822)) (node (node (lf 7822230220957885309060) (lf 1098963530625744908) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1548467) (lf 13798700558169410289718) (lf 1143997876692451352)) (node (node (lf 999903581552459926) (lf 1044931880975925296) (lf 999903581552459926) (lf 999903581552459926)) (lf 581699) (lf 3211535) (lf 94568603549726)) (node (node (lf 15772016811) (lf 7305703361494888349704) (lf 15772016811) (lf 15772016811)) (lf 14363033752) (lf 3211631) (lf 864786792409727022))))) (node (node (node (node (node (lf 1106053) (lf 11677532206) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 7305739390291907379208) (lf 59926672416781) (lf 59926672416781)) (lf 680011) (lf 3482023)) (node (node (lf 11610988683) (lf 14227767372) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864341) (lf 9076626837863919976486) (lf 64325255864341) (lf 64325255864341)) (lf 15906676901) (lf 107215269396544)) (node (node (lf 47830836371475) (lf 1130511268139532302) (lf 47830836371475) (lf 47830836371475)) (lf 1564843) (lf 16577650871) (lf 711654508132024348)) (node (node (lf 6509813789) (lf 1098975076504469552) (lf 6509813789) (lf 6509813789)) (lf 1613893) (lf 3391773) (lf 95668115193886))) (node (node (node (lf 2483134469) (lf 864790092018352180) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 8707745986390446866446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9224371956932425629850) (lf 734173610880778264)) (node (node (lf 1302671) (lf 698134917183275016) (lf 1302671) (lf 1302671)) (node (lf 65424767508503) (lf 8707755012281399296048) (lf 65424767508503) (lf 65424767508503)) (lf 16040911047) (lf 5829873772398985314328)) (node (node (lf 6715326495144419672198) (lf 1062934734143586324) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094009373) (lf 2105529) (lf 7895990175650529263644)) (node (node (lf 3557138469) (lf 1071964473856475204) (lf 3557138469) (lf 3557138469)) (lf 40136939708425) (lf 3408183) (lf 954849989938020382))) (node (node (node (lf 2617319431) (lf 12214435894) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 8560172038198548529174) (lf 97318524477583) (lf 97318524477583)) (lf 17114587351) (lf 878307490923020316)) (node (node (lf 10134659219) (lf 1130511267736879112) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9445777902016500924472) (lf 1515577) (lf 1515577)) (lf 15906717868) (lf 6715398552731947221016)) (node (node (lf 101715094462613) (lf 828752501791981604) (lf 101715094462613) (lf 101715094462613)) (lf 8523341871) (lf 9445881521099733975230) (lf 864776895462899740)) (node (node (lf 1035927981061849222) (lf 1099005862830047336) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1958031) (lf 3195205) (lf 7084369473998944649260))) (node (node (node (lf 4899020807) (lf 116561118134336) (lf 4899020807) (lf 4899020807)) (node (lf 7583703085) (lf 8560118002699601379364) (lf 7583703085) (lf 7583703085)) (lf 1892515) (lf 878297596391964716)) (node (node (lf 117108525703317) (lf 738675560435449868) (lf 117108525703317) (lf 117108525703317)) (lf 12416639129) (lf 13577380161132188991536) (lf 9371810764144247308312)) (node (node (lf 85837127663780156267462668) (lf 1130512369261789222) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 96718788228421268288241712) (lf 3482023) (lf 117658213859356)) (node (node (lf 7046897701) (lf 8707601867903835865096) (lf 7046897701) (lf 7046897701)) (lf 9003002017000365523092) (lf 3318163) (lf 11543642156)))) (node (node (node (node (lf 1597573) (lf 963865984212058158) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 9445561702846107680776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1810643) (lf 3449251)) (node (node (lf 11611119757) (lf 17046683724) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447589) (lf 9076843010646034153510) (lf 103916265447589) (lf 103916265447589)) (lf 1892455) (lf 116553870311459)) (node (node (lf 100615582834835) (lf 1130531059349127182) (lf 100615582834835) (lf 100615582834835)) (lf 1466523) (lf 2105591) (lf 9371657643955939688476)) (node (node (lf 4362313753) (lf 1130511270958104632) (lf 4362313753) (lf 4362313753)) (lf 125358554259650) (lf 3309861) (lf 7084369466302363254814))) (node (node (node (lf 11074084997) (lf 12080218164) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 9445408587055846572052) (lf 26941189316623) (lf 26941189316623)) (lf 6510321693) (lf 878297595049787416)) (node (node (lf 11745353871) (lf 698139315229851656) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 9076861030542101807152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15503777959) (lf 702645111196188696)) (node (node (lf 7896026205551489900678) (lf 747680009770287126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685058221) (lf 2089211) (lf 810733699934355484)) (node (node (lf 125906229436549) (lf 1130538759554515012) (lf 125906229436549) (lf 125906229436549)) (lf 1663115) (lf 3391803) (lf 117658348077086))) (node (node (node (lf 9597689991) (lf 12214599734) (lf 9597689991) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 9445795897723312766998) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 17114587295) (lf 10940022812)) (node (node (lf 1220629) (lf 1130531058946473992) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 9445777908613570691140) (lf 4362543159) (lf 4362543159)) (lf 13503521126143666995246) (lf 9371729699350954491928)) (node (node (lf 101715094446217) (lf 1130531060825522212) (lf 101715094446217) (lf 101715094446217)) (lf 12953575583) (lf 70927023743073) (lf 864776897878818844)) (node (node (lf 2617548809) (lf 1071986464089030764) (lf 2617548809) (lf 2617548809)) (lf 14430150867) (lf 3211591) (lf 864785692898099244))) (node (node (node (lf 10268778629) (lf 117660629778496) (lf 10268778629) (lf 10268778629)) (node (lf 11879702701) (lf 8707908128071660404772) (lf 11879702701) (lf 11879702701)) (lf 1990851) (lf 94568939520044)) (node (node (lf 117108525670533) (lf 882790748511567884) (lf 117108525670533) (lf 117108525670533)) (lf 12953526425) (lf 9224480056519836713138) (lf 1143997876692156440)) (node (node (lf 990895282651873420) (lf 1071947981182058534) (lf 990895282651873420) (lf 990895282651873420)) (lf 869299194305118384) (lf 3326217) (lf 10469900316)) (node (node (lf 7046832137) (lf 7231871349203642138632) (lf 7046832137) (lf 7046832137)) (lf 16577650887) (lf 3490145) (lf 7084369475098456277038)))) (node (node (node (node (lf 1597575) (lf 1144009971320225838) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 8707908112678497615880) (lf 97318390243469) (lf 97318390243469)) (lf 1827019) (lf 3359103)) (node (node (lf 9961448981879698046982) (lf 117655261151318) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 8560118009296671146032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7986864231) (lf 10939662432)) (node (node (lf 118208171548823) (lf 738675560972320788) (lf 118208171548823) (lf 118208171548823)) (lf 2056347) (lf 2023609) (lf 774704904257503260)) (node (node (lf 1297071879068287000) (lf 1130531062167699512) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 1630279) (lf 3375405) (lf 7896071241543333707806))) (node (node (node (lf 13221601413) (lf 12080513076) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 9076861015148939018260) (lf 61026049777679) (lf 61026049777679)) (lf 14832795804) (lf 10939990040)) (node (node (lf 1171593) (lf 738675560167014408) (lf 1171593) (lf 1171593)) (node (lf 105015777091751) (lf 7305793459875714990136) (lf 105015777091751) (lf 105015777091751)) (lf 15638249700) (lf 6420178589958019465240)) (node (node (lf 13745439023113) (lf 1130512368188047382) (lf 13745439023113) (lf 13745439023113)) (lf 4362592311) (lf 70927023792239) (lf 98966515908636)) (node (node (lf 1026919682161262724) (lf 1062958374113345606) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12249124496039062568972) (lf 3522875) (lf 10604118046))) (node (node (node (lf 10134610055) (lf 12885491776) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 8707610890496253411364) (lf 1450033) (lf 1450033)) (lf 1892581) (lf 878297595452440606)) (node (node (lf 29139004465157) (lf 1130534357481406472) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 9076861042636729712710) (lf 35737953542169) (lf 35737953542169)) (lf 1144045712696983726) (lf 98966247473176)) (node (node (lf 237595) (lf 792724804284579878) (lf 237595) (lf 237595)) (lf 17114325175) (lf 17249067201) (lf 954848888547278876)) (node (node (lf 7046832167) (lf 9445399573259522048008) (lf 7046832167) (lf 7046832167)) (lf 64327135043605) (lf 3391821) (lf 11543314476))) (node (node (node (lf 11476787339) (lf 1144019866924875840) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 6789194543922755797030) (lf 1466419) (lf 1466419)) (lf 7315693637) (lf 13087637548)) (node (node (lf 7822230220957885309074) (lf 1130531059214909452) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 417835) (lf 1103514964915290292) (lf 117657945423896)) (node (node (lf 86441664369572064459407374) (lf 1130511270421233712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1153027620231119024) (lf 3260685) (lf 7895981169550786134046)) (node (node (lf 11745468587) (lf 9445480638052814864392) (lf 11745468587) (lf 11745468587)) (lf 14430150809) (lf 3228003) (lf 100067235512366)))) (node (node (node (node (lf 7158066364012550996100) (lf 864790089602433076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 9445795890026731372552) (lf 130303739076749) (lf 130303739076749)) (lf 2056403) (lf 3473791)) (node (node (lf 1171595) (lf 917600) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424645268) (lf 8560172052492199690288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16577798375) (lf 1335408)) (node (node (lf 118209782145171) (lf 891797948303196180) (lf 118209782145171) (lf 118209782145171)) (lf 4362575917) (lf 16443580601) (lf 7084333436405832597532)) (node (node (lf 1368227) (lf 1044942876092203076) (lf 1368227) (lf 1368227)) (lf 14430036103) (lf 3408175) (lf 954849988058906654))) (node (node (node (lf 7231862348606289805445) (lf 7896071254737473241142) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943850287122169870) (lf 6789194535126662774806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6510338079) (lf 878296495806578716)) (node (node (lf 1450121) (lf 1130500272620437512) (lf 1450121) (lf 1450121)) (node (lf 7010591510958326464662) (lf 8560181064089500958776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1941613) (lf 6715389545532692463640)) (node (node (lf 1677893641) (lf 747687708499165220) (lf 1677893641) (lf 1677893641)) (lf 4228309039) (lf 115457138711704186097745982) (lf 7896026204447548293148)) (node (node (lf 88859811120685952352403462) (lf 1062977065811017832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1827015) (lf 3473729) (lf 783720900679024684))) (node (node (node (lf 13355901063) (lf 12885524544) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 7305703376888051138596) (lf 4362477615) (lf 4362477615)) (lf 1876131) (lf 10940039198)) (node (node (lf 99516339626131) (lf 1130538755527983112) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 9445795942803289505896) (lf 101717107974297) (lf 101717107974297)) (lf 111225898279995991999184944) (lf 819738702581776408)) (node (node (lf 1269907) (lf 882796796832153638) (lf 1269907) (lf 1269907)) (lf 1581121) (lf 3219847) (lf 954848890426392604)) (node (node (lf 3825606693) (lf 6493992579054663139336) (lf 3825606693) (lf 3825606693)) (lf 14832804037) (lf 3408215) (lf 116559775957036))) (node (node (node (lf 9887652997285959254020) (lf 622664) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 9445525690541763067942) (lf 16308936883) (lf 16308936883)) (lf 16443580645) (lf 11678277678)) (node (node (lf 1237015) (lf 747682759824424974) (lf 1237015) (lf 1237015)) (lf 1548459) (lf 17114783987) (lf 139648178307096)) (node (node (lf 999903581552459918) (lf 1130531061630828592) (lf 999903581552459918) (lf 999903581552459918)) (lf 1614019) (lf 3244303) (lf 6715398556030482104350)) (node (node (lf 8633859947400709554314) (lf 8560081958509419560968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 761931) (lf 3244399) (lf 105564793733166))))))
set_option maxRecDepth 524288 in
private def p17170 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27440cb81df14e5044608880cc832f00bc02985b4812f120c0da402782ea01cc10180270096059403f85710aee15ec2c6809704be065a5c0c1e30396077c56e8a9316962b2210ec21d036116d6251848316922c940db85b50369123624681b696ff0cac1b78b7d860e089a5bdc48d03692de601781b08563169c15845ff849a17fa5bbc2e306dd160e1a5837083fb07f4239410b813a160c0854b7588c2130a04ec04b01392c261a78374810711dc0398029040e020c584838a96e70bfc0b74107820e1572357c52306ed186613e80cc8c0f181c5338a5303ae296a30ac44d02f5184e25383a28c23021400f46078c0e18360ed81ed14a1181e53081d314a9180612485ff89522c922fdc52314c917e6226835d15d917de37186bb030a1aba2f8c5ff099d17be25783a281f3056c07c45e7893a12da1cec37d073906a60cc81a882cf055c0b3417782b205da0dfc19b037d14ee296853a8a8314b42a0453d8a5a14f229cc52d0a7114fe296853e8bb317c42f745b98be217622b1c5b90ac515be2dc856e8ac3179c2b045798bce15e22eac6070ba9156e30a855a8baf18542eb440b8c32102a2d2c6190b491796300860c8b1b18042c645738c2615ca002c611000911562fd84548b6717e422a45b18bee1152205c5e508150be62d882f88b5f16cc17c455b8b5e0be2002c55b000915862b080048ac7158c0024b5982b62d625a7c04d169d06e60ce81b89677067c59d455f86fe157a596c34d16592cc62978b3096530dfc5944b1f80ba2c7a122c05f048915262518b26819b057c06644ef8a6213ba0ffc1a103fd150e29785428a8f14bc2a343d38a5e15220e1c19f038505a60ad816882d7056c0b5417182b605c20dbc19d036d06ce0ce81b2836b06740da439186fe0e421d1c38107450a060d18280870b0e141e941b1833a06c20bdc15d02f506060ae818082f305740bc439386fe0e4a1c7c37f071d2cae2258b2a969701745a54b5380b22d4a579c52f15e52c360308b0c96270dfc5894b71861a0c1c16041c5803e11940e2422b821a007a112c22505fe08aa2c1c5830c0216025b7c07301352bde2428b568b6b0d4c57b45898b120be42f885b48b2b16e42ca408182ca02025b6c50f06ed107620e83f296d708b404d4b69833e0aec25681c2838f067c0e381c5056a090a2e6c5cd0c2215ac0354147833e051a2eec6150bb92d9e1eb838d86f60e32583c19f05722c1a03ac075084d051e2568146965713545954b5d829e2d725aac05f16a91dfe0ba82370efd182e04d857b8c2215ea2ffc60b0bfd2d960a88b5c872b12041ca409d82ea02725b1c44b15f10e561f183948b5b18642d682f896b72d6c5a7439986fa0e625b0c19f160d2d7e1c083f9074505160a2807096bb00b40384b5b813615fc2e84b59886a05aa5abc37f006e0e4a5aac4a104892d4e1238b1a96a31194233801e969f12641cd4b4d8896152a2fac6130bea11520a3c2bb038d04b60a3812c872b0dfc01d83949697128c58f4b49833e071a5a3c24916352d161ae844f02f9086e003801709120f841ca42138436084c18c4b3988d2135a24dc48907c22ce21cec49b07d60e7258ec14b161f0144038457f8c1615fa14fc00b000e049a14dc29f05fa0a6a583c061160d04be1ad8b0e825704bc009812a95e3141458e44c9833a00d40d844c78992116426341b9891a06e2055c0ab003d04a606381288b8b115c22c84d6847f08fc2968af08b33166430a861a87770d341dd45b78c460be42e285b696870ac4307c61d0b53183c2d4417f86b205fa0b7c15b02dd2d060d081f9003d0e6e1be839a967f0c041898220967b067c2548472967712a402981c496730dfc018839489d711cc29884eb084d2cde19c836687170dec1c54b358c221732579c44f06ba152227fc35515e50ffe1a8852f09fe155c2a3417d82ba05f21ddc1f704da094a1dbc3b707fe0eea599c42b08a12cc61a8854881fb21d444f8551114503de07b800b01f90de60ce802f09160a4c0db437786f20bec1bb455f80760e422aec0050abe1572597caeb0bd12cb61368b0096570d6c2a54b2989020e3a593c483096d2c960cf81c4963f067c58f424587020912591c2471643067c25781c4963f0ae40e34b1d86ae151258dc19f0946071258cc38109420e8a58bc27b058104b6063812c8a9714bc2a541c1833e070258ac37f033a00f400f4b13891a00f41c9424587e20e8a03cc16100f1090e122824306312c461e183c104a507260cf81c882db031c09340ef866605b2070c0ef01c2007a0b6c43502d905fe226815d015e05fa587c52f089613542a44b0d833e12bc0e44b0b865a0dd2584c5c90aeb182c2ba4b0382b62c0a2e3c6130b8d2c1e25781c6960b161c2f545e38c2a16622f0c5f10bc515962b285e096070cb40b745458a5e151230bc4bb0989180e30184e28c0b07dc12846038c2e186430145678ace1812580c32b06dd2bfe1748ae895fb06840d1831895f707dc11345878c2a161a2d1c6150b452be61c18385084d0fb61e683ec95ef09ec0fb832f06312bd619880e515c903e60b7816b066203e2579c15d022a05f22e1c62306ce15a62b485c295e314fc577c61f0b43181c2d0459d8c321672576c15d02fd162e30c858a95d7186430b4ae986520dba573c6170c3216ea0b6c15b01ce05b2572c15b02d9) (q (ReplayFast.packedGroup 6 0xcb450e472185de0ddc13887d70f76201440481870a9e1c8419681971006131c3f884c115960b2c05e87eb10ff03940b447d7910a0d1422187d7110221fc2a784c10e152ce624381b48b670d342d9446388c62ce2385c25d0e152d563078540969f16b42cb820c8dd31ba43ce4a4585d60dca51bca45150616be02e81c086830d040ac82f90b5e16a42d08a3688070cb42e343b98772100c2284b35865a0dca591c4cb072e0f2a2d9c27115fd0ebe0fa825d041d027e1d7809e8ac315842d94ae986962dda571c0a9049d1d563aa879c95c30ccc047816901b6038c2b5841100da007c5a08a23016b02d403c4ad1811a2b4226ac1f704de02a426a835b04a52b7616a826b06cd2b5e266853e95a3021c00f409f813e01e2564c27b05311d563aa8aaf831a22023aac75510ad14f6307853c952712a40e14a73839e29e2526c2ef06dd288e0478a22946f0ab40ba8238944705a451b822693a728ac11047558dd2288c1398881030e1d54195836f060e274c047816916fe28de11080e31457121c0db4a2385de1ba250ec881030e1d524e9c881030e1d5407289d0855f06f415749d1811e05a23bdc2ef06ed03ae07582988e1713342ff46e98dd2062c440460b86a2180e2ab83748bff180c29f45e184f206f42d785cf8b4208ea2e3c34b05ca0dca2dac0f115c91636138834d06e915ee1a682528aef13ec29e4431864610c403e816781b2059a2b9c4a3038515b62f086208ad7023c0b744bd86960b745744399807206c20bbc34902ee14f407f84f905850e363bd807d0e150ade24181b2842306cc0d88457000e2c920cbc34b05c60dca09ec483019300bc0da401181920a02004c0110012065c09e8a92832f01642ff413d832e28740ec81dd042100460088a93032e287409e81d915910ad601a81b48487120425b413d8a522b740088a93032e077450e410780720e32008c10715ba2e240cb8a1d002207ac5574107832e287400881ef155d02661a58afe802300445154043897a07fa008c009049212a40e18197143a004422c84d708960d5c2a3804315ba120c1214043801209242548b25000e070c0cb8a1d13a627440f881e9159229cc15a836d171e2e0c13a4011801209242548b2500ba018400381c3032e28744e989d100222b740f881e9159229cc15b82b51709004656b837d149a065c50e8043002214a456481e5027a29cc2c68a23004601cc035856d0ad62cd42bd839b0732026422981068023065c50e83a7002212da1f1c3e30abd12662408b56871b120c10ac291036d071e25084b682c709ec161401189022b42004cae1032e2874008802102c62b7400481c7144600dc01a803315a229cc51b81cf03c2079423d8a93155e2b245a98b4b145629340218b5d00d615b42e3838d07ae15da004c0070016002424c821515a112660cb8a1d162a090e2948a7303ca2b2210ac197143a0e9c56b84a10a5212dc564848303ca29ca0e3c16315ba065c50e81c7155e07ac5c441c782c62b740108007032e28745c58197143a2d4c58d8a2b045a010c0398b5b15ae071c035860b0ad5071e0cb8a1d16aa090a0b1c021000e065c50e81dd03e207bc0f48a9315922abc539803d007200d45688a3714460eac0b18ad70092071c52682b9038208b41238a2b00e62d6a0e3c197143a04dc24c416388ea065c50e83ab03d229cc0f78aaf03e22b240ee8a9313a627445918b07095e28ac52681c7008604dc10a828f00d606cc2b6848b0b8e2d9c571401195c2065c50e89d313a2004451181630ae629cc2da8add03ba07c40f783a915262b245578b9115ad16d62b98a73032e28742948ac903b215245494573832e28740f481e504232e2456e4163832e28745b5816315ba084453981cf03ca2a4c5648b4b048704e45264211832e28744e989d1090606dc1088a4d171601742da4211832e287409e813715920a4451b4163832e28745b581330046274c4e881dd03e207bc0f48a9315922abc53982110026018402e805915ae2934515813700e62d3c51b85cf052215cc0d880f30402058c03f4211971e071c22b81b7036a0a34108824306320adc0e04b6b832e287401189d313a22e1c56b8b811456010c035856b0af62dac56e81dd03e207bc0f48a9315922abc5398b9180c212bc0e38b8f842a0a3c0d84b6b832e28740398043171a29cc0e78a9300c22dac58d4b8d89422c9a5c0c197143a2c8c56e8b81155e2d4c5c5ca9303b22e262948ac89647016c0cb8a1d03ba07bc5498b23155d2e1e0cb849914392e160db81b5051e2e0e10883189703065c50e89d313a207540f08a9314e601642da44998932012401185cd073500460cb8a1d002229cc0f080bd155d2d760cb81391439087625184b6813b15fc04e4011832e28742c68ac900222a4c0ee81d5043916360cb8a1d03d607c410ecaaf15ba085c04b4011832e28744e989d100222abc0f78b5c8023087410b81b50992115c22c828d038e090c00881c303fe0adc18c421d851e08720cbc58d0056065c5648153017e2abc5c080708b1b065c56480bf155e16345c0c0531526075c5aec52915b916360cb8ac902a602dc515858d149a288c05f8aaf16ba01c451b802f026a009c539458d817e2abc58e802f170229ca0cbc0bf155e065c0e98a928aef14745714197817e2abc0cb81ed15b9065e05f8aaf13a6) (ReplayFast.packedGroup 6 0x16002897d010611dc4bc8021117a00c40cc8974804300840f481f107520774024894312e6255c01c81471236262423d8133029a24c41cec5cd073911ee024802102ba19cc498839d026e173223bc00512fa11dc23d88bc88ef020c002897d005e250c0e8847688f7077423bc95707a712bc592831306122c421c5c1750d4d08260248047008a25e44ab8b07126106a60f881e912e608544a14083800a25f400080d112ea05840af8083003e0e044bc8199874a1f52041c005010625f2068c4850725020e0ce819f128607444ab4005800a01fc000808188fa12da03fc15f02c22d42002c005117a000423e8529096e25cc25181d912ad0016002800108fa00b425b849d1306246c4ba830108360c2420a830f0842147429185130a52261c1f3898b07a626244b9829907ae14dc1438830800b00f40188943117a079402640018cce00140008975007a00c44a188bd03d207944be804d8a5225ca000c00511d6260433383010626089c23b83b3009a08244a18039123600bc45e83870042056c20a842100fe02041c585c90b9615d42b781b30916261c1f383d710561d5c06a800081030eac15b897c80ff00bc45e803906020c3c03f83ab12fa14a428e829880ff00e448d802f117a00841c585c90b9615d42b7807f000301ac000808080ff00e448d802f027e22f2026c00511d626041d983010626089c3ee40058cce0c041898227010623e433889a30e2223440178b5b0f86001405b8910800b26dc017895108f60664016892706f600840ad8073009a059403f806f0ae215e435480050b1e03440d447d582ba1ba23e1c3c10106199c38888d1005e1f0c4a84027826a009a3e1c3130612072c0f1896d137e128c47d8b248e23020c1808313044e1c440f789be8e2307844a8848303aa07ac0d9896d1332128c1708b488ce300f4018895103c22342041c3010626089c333867101061c441e380c08e231f0c103815b006200b438887db123a059403786a90396077c0f1813512be26344cf8b4b12651c46018802d005e081c1d9871107660c0418783c10faa247c1d289230a3a0a74294896e8e23056c38847c3914e00c4017802d16b6239c0f188f50a3a239447388ef06021054187842111fa0a741f387c28107020c33881ef11ea127447a83010626089c0ea81e103d623a447388ed1692120c17081b2810719c433387d912e2020c0f783c71219020e0f78083133e00f44d3c1e11299020e1d3808292e30f040f789b28fb307843ec496f8fba0ecc4c689ab123a0a1c3e247d992de01945b582070cce0c04189822702be10542108161162a00e424181eb134e2cd41f381d512be24644b883b307ae1f624d3c1d512b525be0f5854912dd020e1d9808292df14a44a34955861e10840a38b3509dd19c618983090ce223ee05482528f870f5c14487c28fb71f6c01e8031116d1f6e462802f129119ce15c829e8ce319c433987db11f524a64a483a7129523ee45b8b6b03de2c94251894c8fb719cc3388b6b03c2078c59284a3119919ce338867311ce078c0e588f5163623a2339c66706020c4c113867111f62d6c01884dd0fb619cc4a447db8062078c0e587db0766267c58d895e8fb713743ed48fb92aa078c0e5896e8ce3199c1808313044e057c0ad8161162a00e433889a711f624a41d982070e230594388496f92de2c6c4e1467182c2057c58a8667005e0c0418982270ce2229c0ea88e9164a128c0f788f48ce3137410386710ce70ecc3ed4671918a07544af8b25094607bc4cf466b87de0b0a333c3010626089c3368b5706020c4c113815f061205845ae8b5b0cce09440cf8677003d199e5ad815f02c2199c5c0866b139e08c44b681c5833e0712335c66b0766057c0b08673003e117c3388393170519ce1bf8673170713744d34b818cce057c0b088f911f6137411888e9033e19cc00f4b5b97022d6c47c4b818406081c4a84b5d86020c4c1138981170223aa5abc3010626089c5ab898111d62d745c0c9430412057c0b0866b076625d41bf801f08be0e4a5bbc1cf11792d761808313044e19b25abc3010626089c5ab83c706122d741278b5d02be05845bb82070cce09843398671003d19b60af81610cd92dde47481cb03ae239c04b88f48cdb06d40ce845d003d19ae0af81610cd619b400f4b6b96d6072c0f088b896d724fc0ea88b696cf2d9c0f181d7127d2d9e4a681cb12d12d5e1808313044e2d740af816112da2d5c00f819d16cd2d5e1808313044e2d744b68b5716cf072c4a84b5d82be05840cf801f08ba2d745b381b512a12d9e22e84a903c612dc4df4b5d96ba081433b4b5d88ba0dfc5ae82070cda0ecc0da894896bb06d4473466782be05843338665003d2d6e10288e696af11740da4b35852606ca557c11d0246007a525c43b087a21c250ec355022a05e23cec449022e05ea222c449022e05f2090c355024205e220ec445083a0f2a374c6e90f3a2abc42b48858a0a0d5c441c44b0a8d140e222839f0795111e28184470a8d21fe198887e8dd31ba44414809895a070a403c59d0b2d20161778b3490070ca417483728fe301640e0420f84ba07d4260807d041d1fae0fa81bd04751f5e525817514511d5626687218692110c29f46e98dd21e743aa8721143a0bbc19688070f770d34138836e8e431c842ab87d68e430bbc390835106e6))) (q (q (ReplayFast.packedGroup 6 0xe540f281d9127d0e564ad81cf128d0e2e4ca81e9128d03d60f880f486f30de44b481cf12990de60ee81e9127d091e015800700c2009c45c81d1116d090e184830f058e07c40ec8969095e2d8403082450cd60e8a085cb070c7e12bc5b08061127208b412383a3054224341f481750215087e1d3899e843b00ac07b858f01e9085e49488b681ef079c0f888b681eb23340f2894c80cb11f410e402b817e085c036821700aa013c212841b079600ac24e808080570c24032830106de085c0ae815b0dd201fc02a8053009e00ac07a821f01ee05d409d86bb0d4e064c35c421f932a26441d2898c8437121c10f81b4842f02ec002414b829606140c6864a8297191c0c3868680570144002802b029601c20a8c6590c76064c32d40f7925a074c0e6893101ee24aa032c153084a106c03280bf042e013c029805500a224b449881d702a1085e05f8005005601c20a8c93907c20f2a07bc02f004d01960328007005602fc00240f58a2a2402032c07f017602fc002805300aa019424381b7052203d2032cb3f00ca11f425b809388c21312032c15d16ce1ba44be895700ca0e9404940f5817602fc002805500a602dc03f80f51232246c0eb8529124503d60ad815d0a521ba409a83790cce05941c54093936607444a54065929207444cf402784322ce2000c001000e009c4d187d5012625b4032891100b6013c07a4065812625b43ea8027134600040038065127a014402f80f591a226dc1d489bf04361f0c1ca84810cf5019604a809312da009c4d18001000e0c4c180830902ba019446880bb017e26041278227045e2dec0ba8b5b0ee9019604980ff000202540328063004e268c33984a10485024e3ea8027134600040308053136e23441d489bf09020872013c15d0dd200040038017004e23441d583a7137e26dc388896d171a1f0a013c001000e109420d804f00aa014448889b7074a26fc01384830bce0f2a013c93d004e02ec47c402792a2057c180815b061e009c493815101ea03cc1f28529052d009e01380bf13010006049800101ee26fc0af816102ba02fc46886e90756268c58a81e912a1024e07b89bf0626057c180815b02c2057405d80bd11a21ba41d589a3162a00dc04940f781ee085c05d88d0842f03dc1fa896d03aa073c4c08951006a085c33643f581ee0c4c18484a3164a0fd405e8b1087eb03dc24c89a302ba17344db4397874e0e6a07bc397136e0e043ec84a11632057c180815b061e058412184b708be11fc241801f007e14a41fc83f5052e03da3ecc0bf00010e5e0ae86e900020e5c3ee896d00021f6405f88d08fb3057c0b083a70fb2268a3eec42508362d4c5a383ca8fb32c543e1c1cf12a11c460af8161033e018400f40938446024a33dc301061e14a414c81b68ce725b40ee89be8ce325f41d489788ccf0014480890d0cce07bc010466780fe015448283a51211190e4b48237138518fe0308b208a2b24340eb88fe87a70f4c4ab81ef12d10f4e0ea81dd12f9025e0f5895a8043001400388bd004222ac02c863f06020c4c1e98227012e2daa1e9c63f000a0084455805b00b2015c45c88bd06260c240e988c107c2235412882310a2a0f4a1f0c015002e12741f0463f800a00844558059117222f40eb88cc8b93034423b43d3916622e4464841b06120c3c21088dd058a0fcc1f582ab0fe5008604a80c0800b0004010807f00090f1e32181870cad0de647788f5074a23c203fc48500620e4a002c5c9000a0f1c010807f005e0de42e480050faa2d9c1e9863e80ff0de4002816102be007c22e83810b9201fc010463591de26340b28291123901fe0eb81ed00fe057403886e90c7e06dc33383a512be18d44c6466792ca18d44c8463f83c6199c1d2894a8c6b0b7c5a44379804218fc31a83788c7f172400283c7833a067c5b343798b9223d4010800500020c4c0af830102b605841bc83c7121a19c433d8221129a19cc10189230c7e00b400f467b8626057c0ad830902c2121c01781b700fe007c326826104d6190c323824f097a2d22339cb67129a12a40ef8027132a2c7c49c467182ca2d9449143798b920084002800106f219cc189830904a619c2339c0b7004119c60108425083602dc59083ca86f3270c4cf831302be0c2420a842102c225a4128823116ce074c243802f036e265400f83790522271c1f3892307ae19ea333c99f03c6252231ac15f02c20dfc018801e8b9718d432581830cb515e629485788a3f14a446043e188fa0c3c21084bb08e6147c28a84ee8043001401085c9119a172c18983e106120f0c12981d5164225a22e5c0210b9226cc01085c9119a05742e5899f0b9b0e9c37445cb800a057c0b08b15134d1726000858f88fa2dd425b457983c207ac4a3457586020c3c15b866d00720a621f0c00109760f842ba847d098915d600083e1004200142ba88cc8ae30e9c2b84575897607540f081eb12d225344ca819f0952121c3368955001e11ca2b8c3c1136511ee0f5899487c3000425d8301062608840ccc48709850086000831302be0c040b087d507c2008458a8221033100861e0847707560ea4010447791920e9446243e1800a07bc1f0808300090f863ea80050626057c1848161162a0f8446283a511920f0c12981d7164222e21f0c1ef000906662428616828f0f841c7408383c622da010c3c11335) (ReplayFast.packedGroup 6 0x59e192843302cd1ac60ab81590e11170e2e180d08d570fe444c44f595de08f2075c4f501d51a9e08480d68d330d0c0574697834e1f8a1b8c34b06e11a1e266867b83ea178232dc17f0f691576055855d003d13ae25584ea8a83186c2cf854109f217ba2adc1f50646156a30bc32d16110a162f1855b050a083225dc6170976196a339c88b0fca130444f4199844212ec0cc430f834a0c3a338c5050a9502b61ab80ac8cdb0d0c5aa82b2815f1104057437185ca0dc22f7c2f704ee17ba333c34f1499196e22b84d68c97041406b4647866e0cf44284643894211ca31ac2fd058518361e683da8aeb15d43fa8343102d092e1ab85050aae220a021c24b008517be1608563837608ea06bc34309f62d0c06840d381a6035c2b142f58442121c120c02f036d08f612082f504790d9625183648ba707a4563448d807a12322e8c5d1103a0b6436e45d185a60b2c36945cd85962a222e4c31f041916d619882b489a7134c0178294856b039415a887e888b111442082d30dc516b60ed89f68afb041408087aa8af3159c26f44d3852a15e40da4253890e1312057c4fb0a8101de057807700ba093a03bc4d304a5010e03b8042856b15e415a82948af30a54245829881070d1c2ce8082841707d410545778a5a228a2bac33f068e214227fc44d09fd15c60f38a788adf27b44ee81e713e115ae0aa83f90261157608986148a7714ec5308a7313fd14ee29d81dd03d22942269c4d31692093a29dc9df03a227aa28fc34f06e514563b584cd0e5114060f581ef03aa2a02279c17d00ae2bb2277c32f01da02440b444d195d60342256c40d08220f2a252c1bd05a629da229c45313ed04560de884c80b3186c068402b822a01640154493951227dc0f28a5880b30b0c2568b2500b205e223ec27b0a0a0b0223dca931012151223bc05316911186220821681e310d4078441d80ba1072229c9e903a2286a11cc23905ee0ab2222c445059e1b72222c2d1109d106e20d884e884b12942844421893a11ca20dc1bd10290ede1c483b6822f045c057441588522bd20fdc53303f60c62202c32f035a13cc14b4083810608ea115c113045502b62a68505110502ae05680aa87eb017459243e5889e13fa1f0c437084d0f4e06f80ed003d0e6e0de82cf14ed0e5e37a81090d750c3618682ff052d0e5606e801e82071b7442581030f210e3614b8299007206d21c5c6970d3211ca1bec25106ca094a0fecafd03fa0c621bcc33b066e1e4214ec33905390d9602c8b48861f07cc114429d866e1fd2121c24305390c2602981c085531534097429385ee08ea146c28d063103c60788170848f1414595416186620582121c30d0451087e1988ae4843b0d1c385421b818a2b8210bc34715ad082621d83ec8373079c30640d186860342013c44b004d06a6199856a82c310d42da40af889a02ba0afc03d16f5051e03085ee821700f40dc40f7869e111207acb1315ee0882068c4410aed02be1ac80af03010316047887e812f1414161408395d614fc29d8405055216b2040c27306e901ae226804d814e2bb2024c44f06ba151a015c11506aa0afa013c4d10a02150a011c193031a1a9a010c1870d5500160008027009a00841e9802b00ce0014030804d004200ac033800507a60164011402b805625f40f48942805707bc4d340238042109420d802307950086026802b004222f446680670105008e25d804d061e10841e984a901022c7c03581ef03c226cc4868939129a0df4024848700ce001447a8017000e008c0398b3d036e0a44149892309de03145b4822d013615f42bf855d0ba2114c1cb8b13133d01ae02680810ce224c44bc897d041207a424989430736121c03385d3000a23ac2b78007004601ac0d481371235020604081f103de25ca040c47b12f90136040804d00ce00ac01084a30a52034404b895681a307540ec897280cf00d410d404d8056013445e88b70056077c28f404d809a15e44a1404d83ca0784026406596d6255c5bb8942804f000410e80f7017202f40328487004e086401c80670a5214742ba4067836605840af8b1502b60574374806900ce07740f884b507560ea44af898d0c6a266c5b082df0d61019e0ae86e900d2019c0b0815f162a0c4c0ad8309082a10844cf88f5124624342b883a702ca26cc1218995166a042c1f389c70c8609541eb872480cb087407b80b9017a00ac212841b02ba019407a837907161804374806700d203440a3803b042e042c1e5421782ba1ba4034815b03d212d41d488e7122e252c0b285ef07f21ac20a3c15d0dd2051c0f483ab1291051e0ae86e900d2019c1bc899f02160e9c0a340d186f2067c015815f02c2007c0688381042e051c0f4821e80cb019407b421d81ee001c01380d1043a01962948064843b05741bc80610dd2051c1d383a9133d051e4d981e9129503de015821d119a02f4453815f0602056c184816102ba1ba425a8147048e03dc0d28027043200e458a87db115e05941c6848703660a4c28d88c111c20dcc1b2874e871b22bc0ad8415084223641f383d70ebd03de0ae86e9096a02e445580bd114e056c45b80f703a2230445c8b070c7e22cc1378175071a1e8a0a3c30102b60c3c46484770b920e942428147007600f43ed88d9115e0a7414481650e690876015847d0a5212dc4608461043a0864262406580ca)) (q (ReplayFast.packedGroup 6 0x233c033848713820f0405b80bb017e271448788f712fe2c44113820709ba08cc3df4067808e000c4678055005e01c41c08533062a108c298831708320c2c2098311083e06742cc84eb08e606d44e584a7163a2d940a9893b058603344cb82a7003e2b4405a8250808f0674241864280070dec2558521139211e402380031276145c4e58b6112d60aac18a841906160f041e189c504aa243c0c0877e8007145c185831105420b140a383c307820fa44e2819d0b32121c4e084b90a2e272c24b890f0c7e08b449d8521139213a4001809d0b61000e4e589c5092e243c31f822d12760114001809b08fe1602023c517139614844e484e908f20dec02f824507e22c1c309848f078625ac4e2890f0336011c11b8729054206fc2c885930bea15fc25c89c100ce2dbc47b4729829a10641858aed025512ae4cb8729048a12bc2554729932e0c2c188866b095707644b543eb8a6214bc25583ea8cd72d8433581468b3314cc29883810b31190e29985310702190a10cc5330431094e29984d911a6086610c825287d70fbc284423185560fac118471193620e9c471470991be26ec1d389ae8bef22ec4b383a712c508c611887f2804300842fb87090312060c3a647098f32063c384425192fe25ac18a830b04a22714118897f132e0c0c185836f06c21fba385c9b513420e9c46746f5865a05a20a2c051005a0512249c49303b207344f446cb839a29fa35dc2d506cd1ae62a988a48d63061c38c46978d2e279c50581cd13e51a5e34b81e503b2295a34bca69039e2a0a343c0531649192e1a582e506dd18ee13c864a8c5309a41b3462585920d9a2dbc52d03ea16dc10b45798af20eac1d48a9c836706c40d9800708ae2d2223ec2e108f90c4e1898005097e0c041134177888605da2f0c33f0bc1185e1998a228bcb179431d81910c5117960c3818b0c490a560c58658835703a40d58294807f06ac01f411181ba04422e8c43d087e10ec3d84599895e11ca2beca05074a281a2bcca9f074e2a922bacab9074e2afa01dc03b072115be4ff89fb074a27f22afc457074514f618282fb052d147e0ce853c81e30cc4078427d84fa147a29ec1a104451406216842b10b511fe2f284fc82230f44088429b96260e3c2af848905350d0e23f8483052d00de01b839085670d0c29e82b2807b0d2c1a68b0c807700f401d4037866203b401b816884fb140413e81d703da27b213ec50113e2074c50440c9890e0322088c27d02210e56217842b0ec100ce01983948a8f0634011c1870ea10086011802100461ae40c8870480470654011402183160082242c485071d0a3e016839500e100fe074803e851b0a3c1464243848615d42a381d103d215ba2bac24303e2076c2b7454793c2077452942438486151c0e681e50add151e54081cf1411090e5338a5503b2279201dc32f006e00ec121451f8a3e29dc53c81f113d5147e28f89ff03b627e228fc1dd03b22a5a28ac42d10bd13b6216842b110d0d7621a81a88683029c3ce4325875e166410b42af86aa01aa08ac0a70bf1020641a835d01020d4419683730896145c2a3408186ba0d44040835d025e112c598804d06a213b423d81150a8e132c22382af05de0ddc1b9825706360c94165884e864b04bc3da8815025e11ec42787e508360af613c81f512ba0d02157c12b02060c94157872903061b2a157c12b020613e42e883250d620d1415e8279037a0abc49785a70ab61f92192c6b10e121de43c18791064a099c19f81bd125e147a08ac35d025e204c2258b31009a1ecc1a283510a8e13e426584ed109a04541658279055e16ac2d083970fc602061958080872f09641cb44ed910a0d761ae8834880715e430f435d91460d74196857d080614541ae832d009a16342ba86170ef2099c2764617902a056442786170fc913b63bc87830f221e840d3832309e607d426084ec8cf7178c10646178686099c191852d0d0d183e1398b0a8807100c1ae45158a5a0d74196804d0f6616340ac83491026100c42682790a2a15f6047827302d22c2c18382210aef089c01c8a2a8a2b1a5c3f1832304b207d43398b4e86bb0d7441a44f384ce13343f5439783ea08ea1aec76d072e1dec1ae44bb834e099c5194397914601341cb825704e609c42ba86b10a5a12ec3a087170e521454191867a897709c440a804d072e095c139827109761ac4279454182ea0ab2279c57509e5147e3bc867b0f2113ce3f284cd064a14b40fa85e1109d12ee450876b0f6604543f18813109a14b419281f5059609e41a04397906a0d2c02686b1072e0b1c25d819706ee0c6c195825704e2227c45187b508860d2440a85770fca133416381a70ce607d41068b4f0bc61502276c807041912ee1cb82d90df11166171837688671de40c186c0872f0e5c1728376872f228c1398271072e0b8c44f88150fca13340d3843303660adc0d8845708b2001c0378b2509ae283454281dd158910ce53584bb0ce629a21cbc76d06bb1be402681830f69010e0218616857b1d040c186dc809b11341a7804c842709e42ad412d89920e640b44103825a040a0e4c05d039104b62be8396822b045440940cb81220126071816880870124196851f06ba113c0be82bd09e617e4579815b0a5e032c18c8043042605a4223812c85030a0418c40cb819613b414040af868613ec057860f055d) (ReplayFast.packedGroup 6 0x10a421781a90ca106be1a581ee803b0b7458b4019887a085a00bc0b9009e119400b834d04da07dc0d7837c802f007400b800f0032071210cc34d04da181210ac08f044107be16e816281731a7405c81bf809a06fa0b2c453039e07a4548414b83e2079c4f440fb8c0e03ec0ef81e303962a0207dc1ef039a15c2061c3470b6d02e606180b906da005c00e800f003209c40e280bf08ba06d423280f7896e090a05cc69d006a005c00e800f0032030c13881c5017e11740da82ef01720d2c0cb82fd0582144c12140b9818602fc05e814b05de02e422e846508de059410a80fb01ee142425b852a81f7007400b80fb0ad508560278381095a2c0a07dc00f003a0fec07d416588ba11bc1fd84f682971a74194887f00ce0592061c77b0d1a052c026869d01861534330843f08a217b42b386a1096a139c1338676840f0cb457441ff898208720f7ca7703a22a5a0dfc639031619820d7c2e31659026e194809a8337299453881d714b1060650981811429012e052804a83030e9450d41658cc2061c328414b8d4219dc2608694809f052c235846509ae1a740bf811108d6119426b804f06020602027c46508d6135c26583c502fe1a74061804f03020c0c1968af902ca10dc22885e507ee17420c0c58d0a4e1eea0b8c43d087e198a0b2c5e915d6198439086a482bf0cb43dd85250b190546196836e82971a7401ac115006a052c31c81950529052e01a801d0aae0d44125852f08d611bc00c812f0bca056c1968b0b06e609cc17581ff050100d608a803501a60446330818d0d15034e1a880d2806b04541fd852f006a0d442ab82ef06e60c0421b8b62820f19740c3864c81a7155c40240c3885a1a5205ac4b509cd02761c48aa280ff01fc2ba8a0881370b742c1409784f60d5c04b407f8afa0ea41d58ab680e709ec16e834b057d019e1a78a4480c30d5c23e405f965e1142029c5e50b95013e350854f0d49012e1ac8aec808f09c425e4045808a0e72020c5790add00e65828450806b052c0a8402f89f60022014c0390429000e185800300d61ba2001c003005e00a42418b130a261c2401a85e70a461c4402388d700960104469404b8a66130a020c5370081011e0178b13006a00a400185230e22120c2f385130e1214cc1d389a90a6e130c4d2804189b614bc4524035805e2c4c00180290906144c38485330a6214bc0ce85e70a4626e44de8537006a128c3528472806b00bc58980030052232c2fb852903b2264a014c029005e000c589870a805300bc01a83a9074a00a201ac003005e232c1d58b13133900be01a802f017e02ec0234035806a013c028805300060c54181805f017602fc0308041074a012c0af807f044d012e4b181d712ed01060018035009e014c028805f017602fc00b8533084614c420c819d0082012c49d4041883214cc2118531033a0104025896a808301841858315049e14cc29884190622107c0ce8041121e240c2418473093e127416283f3122a08c448940418a6614c40ce8175008208bc11b897f130a120c210404186160c54127804100ce25fa020c30b08320604209830302de1c0c03388f700820594148892480cf106429984230a620674025406188260c0c0b7830b062a093c20c81811216259c49b88f312f608bc0ba87030d6e059409d81d71242264c08389b48097120c025847280bf01b401a404b893a0f2a020c96b03a6265a01ac02f000601c4020845d036a06dc0628071061602fc57f80b701760c0c1888b1d16ca054c01a851b0a3a012c02f83a5132607b44bd405f88320c2c576837f120e25dc4c7893502ea0d8432c404b88320c2c57689cd124a265c49d88f7121e25fc1b1817502ca1c12020c423062a010405d80b700f101060178311083e0674020801e808f0c5418181b1036e121c1134041963a2d9406640038006012c0208047005e0154038830b0622017c58e81530cd6263c0ed896280bf012c020802f00aa01c41818311091a126c01a4047808e017a025c003008e012c02fcb131341012e00184b503de12cc0f881dd162625dc4c789630432145c290863f16c2051c4d289af135a08b412482a107d213a44d484fd097217c43044041800600a658988c680070e042998531033a00a423983a1033a14c42998381005211cc253848f0832104c211831709d6166400183ab08ea0dec02088bb11be235c1e188ad046e012c0cd82530432234c25c84cf0bfa17d427488db03b61484461404b83ae22fa020c19d07020c54188841f005e06d458e8b65019a007c568809e806b2d940a982988053000c1d5848b090e11d41bd830b06220f0c014804100be018402a88b51176234c46d88ad092a0f0446b84b9046e00d446f8517057e0faa01ac19b09d20aac22a8595037d00a622b83c30916121c23a837b070e0c0c209841f07460f04014802f007200d40d788d311b622b446b88b107ce05c4454824507de124425c83d7076601cc45a88df0eae20ac347804b09d2034c22a402988ae0e8c1e083c30916121c23a84190616067403388d311b6235c12283ef09b2124445a818111be13a4456804b09720e0418a830b005202f458888bf046605d43c24029915a0dec18a8423115201e401483b300e6007c34880c30ac1019e1c0831508460c0c0ce80bb00e202fc03c8227003e04440d84003808e0c54181830b0006)))) (q (q (q (ReplayFast.packedGroup 6 0x2261138487044101e6006808900f105b628783f2824b04942aa86b8824b21f42a7887880770e3c244803a80af015c0b6411f824a047c00641c5850207121bdc51b0a4e0a621b5c50b0a220a620dfcabd141e0e9c5604181837e0602048c41100f10226044809086d310ac216879e86c70b2c13c8361837a0ab21adc1bd0b990c663dc83178a9e1eda18ac6ff0623153c37d430b887a0c0e00c8b2f16650c0613084cd09ea0062179cb2f00310246048800c85c305fc3fd40cb8666032a161c2ef16590afe39f82cb0e650a060f885ac84871c9c0de873e81c7038c04886f4847f10041ed423986a2155c52242378a9e226a033c55700cd08ae1968602843b155c3bd421b8b4a167419b825f037a08e2024c001009101d622483cf086a056c0bd8aed04920384185807484330ccc4e841ef87a2047406f8618821f043c08c8000834702ac11b40b982420d5421a817915da046c20b8001034602e2090c0a1024102e605c8b5880cf019c02141d787220e3c003855e838b2b1c50d81d9152106fe0df8acf074e2b520dfc3ab07522b320d1c00116e601e20cfc31f0c51013e50181d914fd0006000804e801f0004007419d800208aa0b2c0010439053e000821a81ef000410c40ab800202aa070c00103dd02e600080e080e300040e24045800206fa00fc00100890036000801e800b0d6c1ab81c280030014293800103ad001605c800100e20034195851f097e00140ce40b980020a04038c68900e2099405c4071848600040a7852900e1006e1a3823e80030b0c0b280bf048609cc07b801b000206760d182bf0d3503de233845f033e06741b480f6858711b422f84c284870b0c34d4165817e05940cf819d0a46090a0b2c46708be067c0ce80bf096e05920e7c493151229b40e78a0e858b05fc02682748487149c121416582ca114c52c81dd14e10b0e34485550d3d0afe351854f0d3d0aae54988090a8508de0bd8179081a08da153c49d164d0a862a986e4852f031430b40678652019a147c2cd0c7500662a78018803b0d2c00e409785c2025a120c4830481000e0018944850b0c8c142428d85e617ba041c52d010500ee242803a849f0cfc279403782c200da102c003051903ae17680ea83430d442ab84468173093c05c8257040a095c147819f03420bec1958ae30c8219e40c9867c849f02e4127825f0d110a061bb8529029d093e19582570409068e0d081a30a5e0d4418c42158666085205cc257001a19a412f8665017219540c6866e840b11b422f8280833709e4353414f833e066c0a78a7f03a22ab20a7c1cb03c62a4206ac4030e4102e60cf81a106b2093a032c43d0a7d003603282eb06ee003417d8065034606741758297033e146407d4071833e067453286cb15350196006834f0cbe00341a886a3001a0d3433f80650a5a0564006834b066a1a0c33a82130d09019630d844300ca18dc0c5869a80cb1dec2a682170d3d014e2c48430801b0034181837500ca0034292805280cb0034181836e80a7067c0ce805312fe25140e8895880a7067c0ce80b900a6253a00dc0d50ce90056175836e801b0034194832d054e075c006836b0ef5003633a81d700ca01c40d081a306320bac0a9819d02b6003400a815d00360b940938637029e081448b81351255053e48d813512610036006801b029e03ca0ebc19d033e03ec233845f096d035634f84c10d25019603281d7065a0ca4150877b0d06193c06a86368543003400d877b01e619d40cf819d0d06069c5198a3103aa27520ebc37500cb067c0d081a3033a075c032831883af0dac0cf819d0a4603ea038c00515fa01c40eb836b08da117c0cf819d098a1a5a0ebc77b00360cb4006832901e60afc15082ab0d0218cc32481a701aa075a155c19f033a068429d82590c9e061c0c886270c5a093e052824e854314a41bb4071800a2bf4150836b001a00543bd8070854f0aac153864485570afc00d800d01e611b4233845f08e2067415586330c920e2c06a84ba857f18f433781910c55075e0cf819d146628c40eb8a34855718dc0c8864e8337067c0ce819a854f1a040c886308543067c0ce86af01f50a560d38a74851f11b422f83330503130c28f4255814e1852129c25b166d09461c483b484932bb411bc2fb02dd00ce19487ba801f003c019422b801e0a3a10ec00f07a5086e007855c8433003c11540ab801e02aa0fec00f03f907be0078aae81c3003c07041c5801e2b420dfc00f043505c60078b40808b003c239401f801e007a012c025074e0112018c0310721044641787c5098220da083c4a308ed012e02584330e2d02e600181e303ae2502029c1e3039625aa027c00f01161842025c04b0e02064435a404b830e062c3544029863a2b72007c69d0052003c0884035814a2872014c44d009e0e041c180a70795005e224804a801f1a7401a80170d3a003c0268170802f02e402783bb0432029400b802900a5003e05c8273037e003c2a6877a801f06fc026869d001e041c10e81c50bd22bac0f78217030e194a0e2c69d038a11420dfc1bf0d3900a605c827308d6117404786f509862dfc01482248463017c10b400f817211ac22e800e843b08740268656843b02e434e846b08ba05cc0c583c70c5e003e04784c3001d07be33182170cad003e05c827308ba003c5bf822505d206da0e2c0b90d3a) (ReplayFast.packedGroup 6 0x132c146828b034a08a40f9856316e1058e0b188a2855700d41ac807682c7227c26a8163073908d61678790843709ac40a87b5067217e45a283e5012a03fc1c0884f043616ec1d7416382c615341cd8815110a106c42783810676056413581a906ba0ccc06280cb011e0ed4206883502d216ac2d482ab063a09e406d8567112207e400680a311020e4425a838909c22584512823505f1058e19d826b102a058c1c0884f0777106c1d785bb0b4a0e6c1dac0c5106a09e415681090d55058e1738505076a0b540b18834876b205419d826b075e16fc2b3839b035210341b884cb09be12d444043af966e00a41908835018a1db21b8c3570ce1067e451889f033e0dc409743a1817a298a1b8c371033d0e06167884e86e3143c595429d80da00320cfc81506e2098c0cf84c70ce6009c13a841b038629ea0cfc81506e21be4339854d07020a7441a884f033e0e7608a87b4833f153433982cf033d0e6e0c2876c833f1f9418f819f0b7a06142f1876d075e01ec43f4381863a098c14e87e5109e07d4164819f0b7a178c0d385c886e31be41f2837106eb06143da43718ce6131c37c82e704ea09ac54c82d506e1058e2258162833f067c1b382630f790dc63b6883510fe043c04b432584ea09ac558425385560e6a0b1c357162e058c129854a81d30374074800c83f307e404f42e180fa0c92147c12b148508e62ab8360843f1b8427d86f682df0cc410f80df000205ba0b8c17110bd05e60bc8115020903b607680aa820b02e4447843d0172005c1e881950322062c11c885d0f2a1d1c157883b01a20a3c08284fb0c3a207c2b2816107da216a11cc04d02f3062c3d280b9832a02e2091c555113502e60bc81230172045407e4179809a048e1ce82e1024602e42a6801706a20cb40c5837506e61ebc17582e507821e343c9860f04e2041411c877d02f21e1a1b0c32d0b190186578806104a6025a170c3bb0171096619485c6846f08dc44e422b84f203e210ac3510a0a171c172863484170964105417983ea09e419181a701f2096433d85a68173065405c804d042902e60c581790f36005c05c822b073a062c263877d065a062c3db84c10aae171c0958793020a293a115c18b0f5d05e60bc8215831602e408a879a82f302e40bc83b481f30cfc07c42058656182a0bcc35104e608aa0b5c32b04e6155c1b840b9832a02e207cc2d306c102e605c887d009a0f1205cc0b9085a005c21e816b040a05e41c0821508a217a4575801901a203e210ac21505c10e06429886d01a213ec14781050c3a209c2b2816107da21920bcc43d085a05e40c584510f1e13442f4420582d60abc091417983161e5a0b5c0b9031605e4026843d085a081422885e915d605aa102c017040a0cb410a878104e21eec08e82eb0eee08e426383cf0f11085621e842d0461081642987ad01a213ec14781050c3a0e042b2816104121e9a0bcc18b01720134196843d085a1edc22885e915d60064052878682d703443c9411d840a085205cc39d0172013443e40b9817210ec1ce842d009a064422885e915d6034408e40f982fe1fba05cc017076a06443a540a584e2192a016c35515da05e4206802c80ef029403b402d824202e408d800101f20304016816a823b0abc39c401787421bb40c5811d0742005c3d243d18a9e22321e3c4c110f10e8608e817f07420f1c35e43cf825a0f2a1d0c18d078e1b9408e834d078e09c41d08151065a0bac10a84c7025a1b0c37d86d704920f2e13381a714c50226199808f04de2bec261833303ee023c04443c7832a062c3cd811d069a09c41ce8b0b0a4e054210ac27103ee0852102c08f04090eee0c5831883ab1dcc2a7876e823b04740d081d4862f0ee42cd83ae86230cfc18841d5823a01340ea4311837a0e5a0eac31103aa1bb2188c1d503161e920eac11d009a075436681d5044f062c3c341d5862e1bfc18b8311062e0f1c00c84cd0c3e159c0ea86c3062e0eec1ae8226878f1bec18bc11d009a0c5c1e243b9885a17642dc83b8878b062c3dc43c384c2129218bc18b062e10f421682310783062c3db43bb823a0ed402683a2876b01341ce43a38d7a0e860c386b2873b062c1c5c1910e190e1e21e805f0a710c4e40d854f10310c0e0dd801c842b0cb404782150aee1bd2109c3470a5a084a136c32b04e6192a0c0cb130301094e25483f484931304361423989821df20b8c555111901e60b88078838b0b1c0e2421b859e086a024c00b009103f609280fc84470ca411c4205965a07dc1a6826d06260cac10240f1811e03c2029c1f500a5075626081d4823b04740ca818d0d7a04740ca86cd044604740ca8115014e01d418a86ff044f10f437983030df5088e08e819503261aca0f7c31f04a5047608e86e50247062c3cd411d822a029c035825505f60cd408e8123024a07bc000851502de21f421e84510bd22bac29f84cb07e212b20f7c6e503221d4203ac435089201d4045824881c311240f782230116021405580e102f5088e22481ef01da068c07080ab0121014e193815704f2014a076c33101da05a20eac25d09c50246576830701220922027c04f15362a240ea8a0e809f013c0f5822681eb2c4c07a82228707052c50d4221873e0fca102c20504410e0636a818b0f150dfe22b8b7486fb10b43764281961a1fc454981c110121072113c1d313ed)) (q (ReplayFast.packedGroup 6 0x26211dc01b0116085e0f9879a81170a0c0458033032905d60bc86bc81170a0c03d822300360a0c2d983fb044e01f203dc17f0091006e0c5818d00361b94045887f00f6058400d818d10ce1f4442f8879087e05cc26084510bd6175c1db86e88117151c00dc223031a062c00d86e50116058400d818d10ce022c00d817507f2043c0c68845056a21ba0bac18d10f9022e2a3801b85060ca4175808b0036058421f81730506039437a85b3021e01f40ae86e9006e05d41188853056a224a0bac895098e1fa4452888f04ba130404cc389017a2a8200dc32905060bac00d808b8f76065200dc18707f61d8414185b300fa05740c382b70132095c3b986b103ea1dbc141807d068a057421f8217099a187430f801b0aca16840ba823b0116082215bc1870e86061c3b982b5821207a2030c55700c10ace20a839483cb21bc0848844821f0b7c087414b82960e0c507414b8296174c536414b83ca052c53842b190c2034441d403385d600ca150c343071906560ae810d00920a840ca8223062a0ac421d837d08a10ac611183150bd22bac15884610df50ac611186fe82cb05940b442a1832a0a84155c18d0dc90a8635e8195832a088c0824195832a062c05c8794853b116c22b85088527012435e41f183e21b92145c7b70aaa1e6a100c86508c221a20aec1ab040201243d7818b030e057437b80c50ecd05763d7818b030e1bdc3b382e90652057418282b482bb21fc174815c84bf0f44447422786321edc3dc830b0f51087e037829c84330e2c35e4201835601243d7818d10dd07ce0c9870c83570fe400b40d5899a0352086c7ed00fb01f4024810d04460bb440d8787030e1cac07286f5018a0fe4087880b00f6206418987c110221fdc26080d107721882087c27b0662039443f810f0515057605e8150821b1e1c0c687fe80fb1b341138049809201f402687fe80cf2d14086844f0bf214bc0ae80670aae0ffc59883fb07920802048c6d5017220b203ec04d00fa0124414408581f62de413e407d822a0124042804d001e0bb40f9875310f606ac0488861064e01f42608125062d07ce1fc8a4b05da00ac1fd81ab024a07ca100c38507c107ce28081f300be0064068884283e70d1c436885d02261f320c8c54f0227097410040858092044c02681050dce0a8408280850dcd053e27d8386822701240c8804d0dc9024602687d2811713e4181404983e6022c0c987370003029c226806b04aa0bec086811300020124048814e80f308640d480cb01b6104403c4211905e02e436b41f3822a022c0f94201887a133426085fe83e7041436b402b86aa09ec16f802a8117045404540f9852603e20f8c5550df5077600c885301a21d920d5c32f00d601c418281aa811706540c9808b0aa61dcc00786fe8117064c045800f0ee6064c045800f07f20fec3b3876109fe09540f887428117065437f8193032a021635980e102c21bcc37b82af04aa1b8410f80ff03b9003e57a887f0116021400741f181fe07a627d81dd81a215b410441db825a131c531417b8886042427d82b2829b09e419f855b056104b6196812c826f0e6c3da40f7826e03dc13987e481ef20d409b80f704de1f9207bc14d01ee07c40ed825710ea05ec1578647063a07cc2dd88a3113e2054041884e826f07c40ed8201098e19cc09b827103ba20d41008673098e069c53a836d0a4602fc0f441dd96f2084404082b706da076209bc2010ce6131c0a68559026603dc56582f1026e29d40d38834826f0e6415b8b7914722b7c50f813703ba293c15c8a9483e3076c2a6808101f904c61fd8b288017002c003813083b70454155855705f1076612f81d903b607c44f941d9951a076450b41e985ee07a40f281e7142d07a650581e915850be604082aa85ef29a453781f113cd0aae0bd814c84bf2b0c50581dd150505ee43a81890f6903de16c82db104903ce0518062819b0334135825f102503363fe826110e502ae00380f2814309cc574400f81ee103c206817d02f60c1405080ab001e0332145c4d302a9093e2648b79018108f61278aef0ea9083e193820e83e70d9c59b833d102d067e038806f033d05360a6888a82c709bc0fb8296829b21d40a6865b02c5068e13781f70555058e44f814d02c614d407e86f903e6068c13587b50eda0c8415783410702213c0d28898834706a419980cb011e10440b480db0f6a01e604780ab0346044c03c41f383e6058a0a6c1630df208f444f814d03ee09bc14b839a829b14d42ac80fd098e19cc0c2876d04d62ac40548a2d02ea293c0a68835017a21fa0a6c2d5029a2b2a11ec1630df2227c29a80fd03e60e6c062833d102a20d43aa8ae70051086e051800c83e714d42ac80fd098e19cc192409f88860d1c08484fb0d3219b430f82f70b9d01c60358255060e043408980f700e2027a041c5a50b3a2bac2668217037a020c21c823d05ee025415680ff02f5069619e85c2833f0954053810d022601c4060416390ea1be40cf81631146227c26a84bf102a098c0d2854d09b622141ce841b0702213c40a839b06720ccc062808f076a20d40b485a70b560c7413c80cf0b461684145830f0475069640a826306720694427821b07020eea0d2c815097e0f943da839b04c60ce40d48333018a023c206883502d20c7401482d5019e16ec2de859d0b460d5c28282e706e2) (ReplayFast.packedGroup 6 0x400c82730656087403d866707f6084a00cc00d030e00ec000807904de095c0068023022a0abc12a834101fe064c1fd8a4b085e020c04a8019046221c200cca4b085e11442f485eb0bda2bac2c385dd0ace0ac4100801901b2059c04c83b30169025643d886d108607a443240838ff61fbc40081e90ff101e6000819f00771e6c0c9800c80530fec01d400d80020034139832b00f21dbc0068001065609cc0148079808a023c0b480e300d7030406d805280b309cc5858307052d014e043821a8053000400680a10e860164000800d065609cc333821d00a61c343b980190c3a16a4014405380a61caa02cc7370002003405087430002003413982ef06560dbc18280eb00a606ac085821d00b210b40868023014207cc38784cd029d0166000800d01421d0c0298059001a0004195827305de08741b783050eb61cbc08580eb056a1d5a02cc00100461c1a029c00105860032014c279068a0b2c0de8541060100360298059005201ac43c843f00020114065808f01de06a4199816901b61044206885f0002021c00680a30182095c374886716660e2425a85ed0baa159c1d68b2309c901ae029879b00530164029818d0f6e000404780c502c603bc1998169019e06a4214818d00d61e943c383390dd200a40c685bd0b8217742ec87a9071208fc228406b831a1e3202cc75101ae014e0008023034601e408a82af0682014c3a7871f0ea61ce43a584cd04f20162029c001033e095c035833506820abc08a80790046020c3b8876500a6214a041c00100460c7414180790346025421680d10ed21cfc39382bf02ba020c2dd40d1887611442f9856900510256000807900461d6404a875b01a21cea0bbc1f10df1057618e823a821f03140874035865a1eea015c0350055028619580a0822f0df437c411385060652085c28302b901f6141807c820b04cc08240e7826605e2043c08703f1025600081a30e46098c18e86230ad208ec157873a8047068c024400187f600043ef80010fce000404a843f01ce008c177832d0f76042c215845105e61f02085c00101ce008c06987e881cf00043588094807300e43dd40958002077201cc2ff007101964a98b4e80030fe40004039815215ea000c0230072034c000401b834e099c0ed40018002008c01c810b00ca10fc0ac801b0646025421688a51136224c40c852d056a0f34429820704ae069c59981f50bd217ac20585e3041a0ec4105400180ca10fc04a842d08a217b42b384c10002099c08b406580720254011800101a6174408580e6803700e401180d30036000404a878d0072008c08580650219042e196807b85de1eea032c01b068a20dc08988388073006c0118095000202bc01c8065049601ea032c1870ede08541778187085a01943b94039807210ec3d740398e1a10b401c87a881cf1ee43db81ff0f0d02be073878c812b02540f7888909da221c01180d3004602bc1038271111e10fc4468231101502be42382b5111d025601182ef03de042c03d834b015e061c17783950ee61dbc032c349069610fc11884510e5617a413887bb0b162bac17e82ff02ee019404a84cb0af501ee01182ef042a0d442ab877b04e211ec0c3807a842b061c0f9c7670e861dcc15a876082331414578821505820464300410b83de006c073c1870e6d02be282855715e21dec10a819702320bf430082c0804707cc3e883f9098e008c11381f3003602bc0738b5909920f1c43c8829034e099c1d040af83e621bc0f98867087607cc11383c7079a02bc00081f3044e0f1c263842d003611442f585dd0dd220a41c483db07b20a24143852714d2042c55d40af898e089c21681f30002006c37480af16660e242f58ad30bba042c1ed83d9051229d2113c85f03e70634000877d07f20fec0c680010f5e089c0f7843b00020da400d831f08a21e343db85ed0be609a426085670ad2138c265823b03e61e4a11dc3370c49089e1fd818d0002174400d822700022ccc3d442278be615a418f87b90f1a0cf413286ba842f069c3c64213844e1e1a0f9c3570a0a2d320f7c0010f490776000877c834b13042ee85d704a20e242038409050a0f6208bc4e7096a1ba206bc18d0e19008e06b80010046085a06bc001031a07ca057c01b1051022e13c82c901ad01ee3a1835b0e5500061fd800080b30b2c0574053863a01ea000c001022a014c08b819300b201341a0886280b3045c0c98053034a01340ab801b104205fc15787f9107a022c02c41a5809a21a208bc0530ec60d043ae8117009a1d2208bc01b0e621c4c191817f055e1c9439e825b00f70b240d24053872a07740c9804d003601ec0f7852d022e05fc0358341055e0cd442e87cd0ff6014c41f41178092045c41141ef80f60d04438407b887621f403d82af04aa03fc0f4883b0f8e00e601c843083bb0134157817f00f60e540ee806b0682095419a874b0e2a1cfc39380ff059209e40f785bb0b4a090c15641dd80f610ec10981dd0bd211420eec3e915d603440ee871c842710ec38d87450ea61cb416481ef0b82176459940b590d21834438408b8f96084c41e401b803610bc215842d011605e435681610dd5022e1fd82b30037022c0bc801b0d7a022c141817f0329022e141807b0115026643d80b510b1022e00d823b02c221fc04584c70dd200dc3be87a50f6e1e6c3d484c104d2))) (q (q (ReplayFast.packedGroup 6 0x146429e404184e2017a01fc2eb001d00d622b80928053039407181bd01f1009e0138035033e01ac09b402781ee031401a802701fa045409b402781ee00d40138559022a031409b402781ee09bc02080cb005200fc0388045017a009a022c06d008a1ba455e83ab141d009e2c7804101ee00a401f807101961ba403b81cf004e06b40e381be80ef0cbc2a4806f845214741864027808203dc014803f00e2031401a832f04de0fe40658087039e06b425b802709421474037814901e603a2037cac9053209dc037812d030a0b3c082406f80fa02d407580d700f606f40bd406d808a2b1a01fc08d007d011637481c5029618fc0c04041808a00d40378071026d00d61fc804d00920284073832b04e6032c1b7830701ea0d4418283770f760284026808700da055401a807709f6020201ac08701960134050827306561eec1bb836f060a0d4418380f500da05542a680350c7e0c240e184a3005e06f4020807f04c20a8c03c403584e6032c1bb80350a4609f201ac087043e01bc065827306560ddc1b78305060e034c05d803481a703741bd407981a605ec03c415582aa017a036c809053a143413e80fb00da01bc0db80e906d5055637481550c7e0c240e184a300fe01040f581ed143105560de8a8714fa0b2c0f581ed04c227d4547883700da067428c829880b70bb402d40cb87f2055417682ef00b601ae0658045011e0ccc035816882ab0bb407b414f877a109a0a6c4b5005d04de00c8049030a042a066c06d1649000600080cc81ef000407b412d800208d2081c00102050496000867282470004222411d80020de208cc0010835045e00086c0822700043de411180021e0a086c0011115042e000876c820b00043a040ef80022072075c0011081039e000884e81cb000442440e38002203206dc0011121036600087e081af000443540d38002225a068c001113102e60008790816b00043cc40b380021b8a057c0010da502b6000883281470004412409980021b7204ac0010df1024600087c8811700043bc408380021f3a040c001101d01f600087fc80f7000443b40798002228203bc001102d019e0fb819915f5007e2988533003d019617d8b7c80bf000440a405b8032000409b81150002016407b80fd106a1db41ba80011132228c220831d033e05fc44586730fca0b8440a40598002227a024c0010f69010e00088a2807700043f2403593a62dfa017c0011101008e0008834803700040d387c88033000443a400f80020202006c2cb0335000600680008017002c0d8400d8356003c0068236801f003c0d0800d0032222405c86f68033003c1a881a1001a1534069877b05de200c12b827304e20dcc17e831b008611ec00c8767030e1e343c0803b0f5900660d08066801f003400783f90031003e091886e801b1534006801b0046003c01a4023869a09c42c6837705fe0b9403b400f855200360178023001e00341d14035801e00d2011c01b0046003c02680348047153400d802308b2065c17e804385c60d4408c40238a9a006c1a88803001e008c02480ae8047006c2a6835108f6008c007802f00861cac0c38786808715341a882ef06e60c6c3bd827304ae200c007803b8076055c0c387930efa06f41658279067e085c0fa895d169e136c2f0403b8e1a1d0c38c81bd05960af201ac1d5030e0c62017c04d0035008e00d8023030e01343db4023801e1dba00dc00f003603f40c381150515006e3a885550edd005e02d80c0801f003c00b81050629005e0078019065a005c089854d06a2010c307812d098e0064108801b0f4a062c376401b87d2153405c86fb0d7a1b0c12485c7034e04ac3708109147900660b880b903e1003e00b854d001e0494189832d100a065c02c82ef0ef6097c1828335069e131c2da8257063204b40ac80190a9e20e442a87e90646069c13c81f50982019200cc159114a214c41b87e70a5a13ec08482cb0299003e0698017003221fc0b0800f021e0314072807d05da0a6c145818d098e05c42a688670fa2215c1e38389016602f405d8027144e2a840aa822f03922a2a00cc3fb022a0a2c0c68115051605c4216801707d220a443383cd015a112c42b838900321f44047833302d2033c1ed85db0b4a1ffc0f28845068a0d8a00cc17110ce056421683e90a9a1ffc43c81e5108a07d41a2825d034a167c2ef820909f2150c2658310802f1534097854d06c20492006c18b0431000600b8023000208e401d40018002039c08986d701ce000437680230002003400b801902260d4407385570c1e04b426386fb0d86092414a4019830e006200bc001002e039c37b802301ce000401d832d00be09c41b080350c961444175811d098e006c36c86d1022200ba00dc2c7001a039c000801b0dde066c36d401b804604b4163800d01ce000403c86fd0d8a092400d4079898e039c041819b04920f2c35f405f8002039c37680e70002017c37f800d01ce00041a486cd0d86064437d405f8076008c00680e7000209b41ae80790dfe039c08b843f00f6017c230403b801a061c01d408381ce02440cd86de80f71b7c15a86f080f31b3c36382b50d9100ee00080188047000407382ab0019006607386b2801b000407386bd009a00640bf81150002039c14980e7002e095415780ff001900660008174801b1b8437f86e501161bda000c00d030e) (ReplayFast.packedGroup 6 0x13403380050a890096289802116561562010c009003e00dc294800b003a00042918a9a803f000c251801f0ae61a1c31f83f5012e1564012401f801200c4038801f0a321564036807d0a5209ec01683310541007e01880710a52002400184a30016016400e802113162a6c1988123005209ec1a98343003d00c626a804c804b000c251800b003a000425b8481006100261fc8003094600240668147004e148c0304009801200e4123804c8013148c004801d0ef500260138003020e128c1b28b61169201c402e8133001600740608499024a131c5508aa71402290455880250a1a0022001c041009e000c120801d05d61aba001c041008a000c292800e8007011400180410656013c00e805301760282022c041003a0054175804506ed010603a80028037016400e80d9005e02b2001c523003a000c041877b0081000e041804f027a00741968125098e192c04582c706ee054428c850d0a7a0024039800314f60a9400d408b898e0494027813d0016022c04c8525152a072c53a409994d2072c541408b8016007455885251531020e027813d003a01c4001800b024a131c5588a7b0a4a073454c407d8016148c03e404f801600742918529009d01f603c801d02060a3a030c00b098e0494098806080df01e4037404d803201e4024801d03120254013800b0ab201c4026407982e601da039c1d303be295a038c07100b1012e537801d155601cc05b80bb009628a4510822502fe080c089822f04662a3459d8ada80e700745558a6f03c2285a025ca6f003a2aac05b80bb1442089410181170116012c0c487d70106051437a4069948e292404c89d880c3287c56c809915a501461578136805b01640168136809b131c0928ab0808f012408080e68083025401fc10b030601da008c469002207ea018caa315520264501402f84ce069c001402b809a03ac16680a2805309fc27882a0800700a4530800313be00bc52e806914be00ac0a98a5b00aa2d7c25781b8805f00ac00189df07f600c2001c02b0052298404f802f14be297400183f903ad000e001894307be0f741df814e805700fc52d8527005500fe0148a61012a010452f806914ba0f8c01f4041858e00a409d8a3b048a12bc07d403f828228ca015c00b14c900a600585fa803b00741af804701ee00ac00e804701ee01241af80a5026d0076014803b005204942638059005a03dc023827b0016095c0868049003209c4194804105ba0d14030810b021e09641258043099a1d5406a861f096216841cb81bb00e600740ec836b00a200fa030c20f00c202aa03bc07900b1011e03b801900ee04340738047059e00a4263812500fa0f5407b82ed0536027455d4077801600a40208059005a012403b803b015f039c11e80428157165c57587550085029e0c1804880fb03dc02c802d01b605841fd810b00fa0122015c02b00d60d54090816f081a05f4576811b016203b2052c10f03120252050c30705ea0192017c3ab005d027e1d4802e81330e9c0174069874a00ba031c06900c501fe19881648027004c055404d809a026203ac027008d01b61fc81a1008f01d404a400b8016016201fc0c7024e141c094400b8142002c01f82ed013d002e00580a7014200fc03f82f08017029c050803f05e2002c01381248017029c073802d00da012408480a1007e0bc41f480f7004e008c263804700162902036c54d007e03f4097803f00d9028605080270a9a00fc07e8019007609a405280a70896039c02f801904ea094a053c54d007e221407e40a58a9a00fc09780fc814300fc04fc07502ed01de11180f6807f153401f854d06ee153407b82eb065201041b9854d001e0d44175834b04c208b401680e70232010c02484cd013e034403b808187f2025203bc22d01ce0464016804902020b4c03b4037810200dc059409981320b24057409d871200ba049c44302b213343aa80c304ba187c2d0828c81030b6c16c80a2804300b4010401b803603ba03fc3f901a1007e00f81fc807300e4138807f05762db203fc0a505fe0d341388ae280fb060c04a4047807601642638125079500e61728271007209c41bb82710f760cac2638125008e0d4c17e82c1049a093c291807b80f601f453181ed14dd01f60f381df155501ee54c8ac303c629a203ac05900ea01e6016804880eb062400c406f83120122034c13f027228ba031c9d7026a276a026c2d105ae03ba01bc2d5015d00b60bf8037014e0134036805f00c6006429a8551099a15645598463005a01a41a0804d0032018c03685510a6a156402f84cd1566171423180a7005a01a403580a700ea036c1c7810d013a00ba034c0e70a6a034421284fb156900b6031804d143a00b4035406380520b12029c029160100de08a8042805300a403d8087004e09cc07b832f0042058427781a9011e0594207840d07fa141c08f8220805301ec0138273004203dc197827304de01ec03c810d010e009c0b084ef0352023c0b480df02ca104402980bf006e0ff4140839f0a06018c07f802f0996033c091809504ae01bc294829100d2050c2c2859d0b4a00a41c489ef142207444f1406f865e01fc2c782a700dd01ee013827301ee01ac0b080e107f901e608e807d068a02d203bc37704e6131c0928a3680e309ac133808280db0064131805e802b0ca400a406b8032042c0c78094808b)) (q (ReplayFast.packedGroup 4 0x2400e801500360cbc18284bd000a04cc03c8377003e030402b837a803f00140998079053e2c3a00dc009011e042c00e84bd001a00142d782eb0033060c009c00500b201e400e8111078602e2007c087001100360198031001304940068009098e02a400281330006016400e824f029a012a006c00700660022003c007003100260038019000a01e400480a70215002602f8077003a049400584c700b200ec12e8ab10aae0cb432580ae800f01bc002c095004e00140018059003a04942638071029a2aaa002c007012a0bbc19687bb004e049400e8ae90009001e003809500a2007410e8043003a2ba418d80270ef600e41a582e70016016403c80490076017c2878092800f020404a800b00f200740038009005a087401385b3001e004c0248043001a008a009c00300b2007404880ef010a06cc017400f8006007400d81b301090026177802c800f001c177805a800f009c09280058006007400281c30382115c01a8007036a01ea002c00300b2007407d827d019205345468aab03a62b0a001c00309460074002800900720fd40098523001d004e04d850d035d00260028003003a15cc1a6815f002a000c2518b4900ba041c004800b002602542918062800b0084004801f006e14a400184a3001600742898025153601c40358333011e) (ReplayFast.packedGroup 3 0x90006001c1958001069a00e4002815b011e003437a4005807e0012000c05f000e00040018009000a002c02c80790092008c02187550c3a16a413680e7008e08aa006c01101110006004800102d6001a000c009003a081400484d500da00140998003005601e40958103003a00041788a3e8007001c175801d002a12f400d800f001a0024002813306ee000c032837f0386004c0c1810b01e201fc0d4840f081a005c0b683fc802f007402a801680070024047810b003a00541828405097a003400280190012006c00e84bd011a005400680050266000c02c8079061200f4140810307260534034401b85d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17170 : (runProg 6 (evenMask 217) (s17170,get4 s17170 0) p17170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17170 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5541,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,Z6824,Z1095,Z1095⟩,(R u45 Z2302 45),Z3823⟩,⟨⟨(R Z269 u8 8),(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1304,Z7582,Z1304,Z1304⟩,(R u113 Z2551 113),(R Z4450 u112 112)⟩,⟨⟨Z518,Z6122,Z518,Z518⟩,(R u93 Z1487 93),(R u124 Z3030 124),Z5058⟩,⟨⟨Z776,Z6474,Z776,Z776⟩,(R u113 (R u65 Z1701 65) 113),Z3386,Z5229⟩⟩,⟨⟨⟨Z35,Z5601,Z35,Z35⟩,⟨Z1142,Z7022,Z1142,Z1142⟩,(R u109 Z2324 109),Z3885⟩,⟨⟨(R u72 Z331 72),(R (R Z5865 u112 112) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1360,Z7647,Z1360,Z1360⟩,(R u113 Z2604 113),(R (R (R Z4716 u62 62) u120 120) u126 126)⟩,⟨⟨Z555,Z6200,Z555,Z555⟩,(R u29 Z1503 29),(R u124 (R u108 Z3094 108) 124),(R Z5105 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z1810 103),Z3540,(R (R Z5280 u102 102) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5658 u112 112),Z88,Z88⟩,⟨Z1173,Z7338,Z1173,Z1173⟩,(R u45 Z2394 45),Z4134⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5986,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1408,Z7704,Z1408,Z1408⟩,Z2750,(R Z4961 u112 112)⟩,⟨⟨(R u16 Z577 16),Z6352,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u29 Z1565 29),Z3237,(R Z5133 u112 112)⟩,⟨⟨(R Z983 u84 84),Z6656,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u104 (R u103 Z2009 103) 104),Z3618,(R (R Z5429 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5724 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1208 20),Z7506,(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u113 Z2511 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z492,Z6026,Z492,Z492⟩,⟨(R u124 Z1443 124),Z7844,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R Z2863 u40 40),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6411,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u16 Z1623 16),Z3325,(R (R Z5176 u62 62) u126 126)⟩,⟨⟨(R u20 Z1001 20),Z6795,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u108 Z2176 108),Z3719,(R Z5494 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5550 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z6833,Z1114,Z1114⟩,(R u45 Z2309 45),Z3853⟩,⟨⟨Z281,(R (R (R Z5805 u62 62) u102 102) u126 126),Z281,Z281⟩,⟨Z1327,Z7587,Z1327,Z1327⟩,(R u113 Z2556 113),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z531,Z6134,Z531,Z531⟩,(R u93 Z1491 93),Z3051,(R Z5068 u112 112)⟩,⟨⟨(R u16 Z783 16),Z6486,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1723,Z3456,Z5241⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5606 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z7158,Z1146,Z1146⟩,Z2329,Z4056⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5956,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1375,Z7659,Z1375,Z1375⟩,(R u113 Z2614 113),Z4906⟩,⟨⟨Z560,Z6218,Z560,Z560⟩,(R u93 Z1527 93),(R u124 (R u108 Z3098 108) 124),(R Z5110 u112 112)⟩,⟨⟨Z908,Z6556,Z908,Z908⟩,Z1828,Z3575,(R (R Z5296 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5688 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z7364,Z1181,Z1181⟩,(R u109 Z2421 109),(R Z4170 u112 112)⟩,⟨⟨(R u65 Z440 65),Z5994,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z7725,Z1414,Z1414⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),Z4972⟩,⟨⟨(R u108 Z595 108),Z6362,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u29 Z1569 29),Z3261,Z5141⟩,⟨⟨Z988,Z6664,Z988,Z988⟩,(R u103 Z2019 103),Z3635,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5737,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1216,Z7517,Z1216,Z1216⟩,(R u113 Z2515 113),Z4326⟩,⟨⟨Z499,Z6050,Z499,Z499⟩,Z1451,(R u49 Z2895 49),(R (R (R Z5019 u62 62) u100 100) u126 126)⟩,⟨⟨(R Z718 u80 80),Z6426,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1643,Z3339,Z5182⟩,⟨⟨(R u20 Z1005 20),Z6805,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2189,Z3758,(R (R Z5508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5575 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,Z6842,Z1122,Z1122⟩,(R u109 Z2315 109),Z3866⟩,⟨⟨Z290,(R (R (R Z5845 u62 62) u112 112) u126 126),Z290,Z290⟩,⟨Z1347,Z7622,Z1347,Z1347⟩,(R u49 Z2576 49),(R (R Z4605 u102 102) u120 120)⟩,⟨⟨Z542,Z6150,Z542,Z542⟩,(R u93 Z1495 93),(R u124 Z3085 124),(R Z5093 u102 102)⟩,⟨⟨(R u16 Z790 16),Z6498,(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R Z1760 u100 100) u102 102),Z3500,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z7202,Z1155,Z1155⟩,(R u45 Z2334 45),Z4070⟩,⟨⟨(R u72 Z382 72),Z5964,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1383,Z7681,Z1383,Z1383⟩,Z2628,(R Z4917 u120 120)⟩,⟨⟨Z564,Z6246,Z564,Z564⟩,(R u93 Z1532 93),(R u109 (R u93 Z3150 93) 109),Z5120⟩,⟨⟨(R Z930 u84 84),Z6568,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1934,Z3593,Z5302⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5701 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1196,Z7489,Z1196,Z1196⟩,(R (R Z2456 u40 40) u44 44),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z462,Z6010,Z462,Z462⟩,⟨Z1419,Z7761,Z1419,Z1419⟩,(R u103 Z2830 103),Z4979⟩,⟨⟨(R u108 Z606 108),Z6382,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u93 Z1583 93),Z3273,(R (R Z5146 u62 62) u126 126)⟩,⟨⟨(R u20 Z993 20),Z6682,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u109 Z2122 109),Z3645,(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5742,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u72 Z1235 72),Z7556,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u113 Z2519 113),(R Z4354 u120 120)⟩,⟨⟨Z504,Z6066,Z504,Z504⟩,(R Z1460 u84 84),(R u124 Z2976 124),(R Z5038 u120 120)⟩,⟨⟨Z722,Z6438,Z722,Z722⟩,Z1654,Z3372,(R Z5189 u120 120)⟩,⟨⟨(R u20 Z1009 20),Z6812,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u108 Z2224 108),Z3763,(R Z5522 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,Z6872,Z1134,Z1134⟩,(R u109 Z2320 109),Z3881⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R Z5855 u62 62) u112 112) u126 126),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,Z7638,Z1356,Z1356⟩,(R u49 Z2587 49),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨Z546,Z6182,Z546,Z546⟩,(R u93 Z1499 93),(R u124 Z3089 124),(R (R Z5100 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1787 u39 39),Z3528,(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5652 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1169,Z7286,Z1169,Z1169⟩,Z2382,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z5978,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1394,Z7691,Z1394,Z1394⟩,(R u49 Z2682 49),Z4926⟩,⟨⟨(R u16 Z570 16),Z6270,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u29 Z1555 29),Z3232,Z5127⟩,⟨⟨Z934,Z6588,Z934,Z934⟩,(R Z1948 u40 40),Z3613,(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5716 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z7500,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u113 Z2507 113),Z4212⟩,⟨⟨Z478,Z6018,Z478,Z478⟩,⟨(R u20 Z1427 20),Z7790,(R u20 Z1427 20),(R u20 Z1427 20)⟩,Z2841,Z4990⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6404,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1593 93),(R (R (R Z3314 u112 112) u120 120) u126 126),(R Z5159 u102 102)⟩,⟨⟨(R u20 Z997 20),Z6773,(R u20 Z997 20),(R u20 Z997 20)⟩,(R Z2157 u44 44),Z3677,(R Z5474 u102 102)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5748 u62 62) u120 120) u126 126),Z244,Z244⟩,⟨(R u29 Z1255 29),Z7572,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2530 49),Z4378⟩,⟨⟨Z509,Z6082,Z509,Z509⟩,(R u29 Z1483 29),Z2999,(R (R (R Z5049 u62 62) u112 112) u126 126)⟩,⟨⟨(R Z771 u80 80),Z6458,(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1658 u80 80),Z3378,(R Z5217 u112 112)⟩,⟨⟨(R u93 Z1076 93),Z6818,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u124 (R u108 Z2278 108) 124),Z3773,Z5535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5542 u100 100) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,Z6828,Z1107,Z1107⟩,(R u45 Z2303 45),Z3826⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z5784 u62 62) u100 100) u120 120) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,Z7583,Z1307,Z1307⟩,(R u113 Z2552 113),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z519,Z6124,Z519,Z519⟩,(R u93 Z1488 93),(R u124 Z3031 124),Z5059⟩,⟨⟨(R u16 Z778 16),Z6478,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u113 (R u65 Z1704 65) 113),Z3427,(R Z5230 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1143,Z7029,Z1143,Z1143⟩,(R u109 Z2325 109),Z3886⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R (R Z5868 u62 62) u112 112) u126 126),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1364,Z7651,Z1364,Z1364⟩,(R u113 Z2605 113),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z556,Z6210,Z556,Z556⟩,(R u29 Z1505 29),(R u124 (R u108 Z3095 108) 124),(R Z5106 u102 102)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6550,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1815 u100 100),Z3564,(R (R Z5281 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5659 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1175,Z7342,Z1175,Z1175⟩,(R u45 Z2398 45),Z4136⟩,⟨⟨Z406,Z5988,Z406,Z406⟩,⟨Z1409,Z7718,Z1409,Z1409⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4964 u62 62) u126 126)⟩,⟨⟨(R Z589 u44 44),Z6354,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u29 Z1566 29),Z3258,(R (R Z5136 u62 62) u126 126)⟩,⟨⟨(R Z984 u84 84),Z6658,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u104 (R u103 Z2010 103) 104),Z3619,Z5436⟩⟩,⟨⟨⟨Z139,Z5732,Z139,Z139⟩,⟨Z1210,Z7507,Z1210,Z1210⟩,(R u113 Z2512 113),Z4252⟩,⟨⟨Z496,Z6028,Z496,Z496⟩,⟨Z1445,Z7846,Z1445,Z1445⟩,(R Z2864 u40 40),(R Z5007 u112 112)⟩,⟨⟨Z671,Z6412,Z671,Z671⟩,Z1624,Z3327,Z5177⟩,⟨⟨(R u20 Z1002 20),Z6796,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u108 Z2177 108),Z3722,(R (R Z5499 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5557 u62 62) u102 102) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z6834,Z1116,Z1116⟩,(R u45 Z2312 45),Z3854⟩,⟨⟨(R u72 Z284 72),(R (R (R (R Z5809 u62 62) u102 102) u112 112) u126 126),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1328,Z7592,Z1328,Z1328⟩,(R u113 Z2557 113),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z537,Z6136,Z537,Z537⟩,(R u93 Z1492 93),(R u124 Z3079 124),(R Z5069 u120 120)⟩,⟨⟨(R u16 Z784 16),Z6490,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1735,Z3460,(R Z5243 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5618 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1147,Z7165,Z1147,Z1147⟩,(R u45 Z2330 45),Z4062⟩,⟨⟨(R u103 Z341 103),Z5958,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,Z7673,Z1380,Z1380⟩,(R u113 Z2615 113),Z4910⟩,⟨⟨Z561,Z6238,Z561,Z561⟩,(R u93 Z1528 93),(R u124 Z3100 124),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨Z926,Z6558,Z926,Z926⟩,Z1834,Z3577,(R Z5298 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5693 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z7383,Z1190,Z1190⟩,(R u109 (R u103 Z2422 103) 109),(R Z4172 u112 112)⟩,⟨⟨(R u65 Z446 65),Z5996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1415 20),Z7726,(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2787,(R Z4974 u112 112)⟩,⟨⟨(R u108 Z600 108),Z6366,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u93 Z1580 93),Z3263,Z5142⟩,⟨⟨(R u20 Z990 20),Z6668,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u103 Z2029 103),Z3641,Z5457⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5738 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u20 Z1219 20),Z7518,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u113 Z2516 113),(R Z4334 u102 102)⟩,⟨⟨Z501,Z6054,Z501,Z501⟩,(R u124 Z1452 124),(R u113 Z2933 113),(R Z5022 u102 102)⟩,⟨⟨(R Z719 u80 80),Z6428,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1645,Z3351,(R (R Z5183 u112 112) u120 120)⟩,⟨⟨(R u20 Z1006 20),Z6806,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2209,Z3759,(R Z5511 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5577 u112 112) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,Z6847,Z1124,Z1124⟩,(R u109 Z2316 109),Z3868⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5848 u62 62) u120 120) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1348,Z7625,Z1348,Z1348⟩,(R u49 Z2578 49),(R (R (R Z4614 u62 62) u102 102) u126 126)⟩,⟨⟨Z543,Z6156,Z543,Z543⟩,(R u93 Z1496 93),(R u124 (R u108 Z3086 108) 124),Z5095⟩,⟨⟨(R u16 Z793 16),Z6500,(R u16 Z793 16),(R u16 Z793 16)⟩,(R (R Z1761 u100 100) u102 102),Z3501,(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5638 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z7203,Z1158,Z1158⟩,(R u45 Z2336 45),(R Z4102 u112 112)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z5966,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1386,Z7684,Z1386,Z1386⟩,(R u20 Z2638 20),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨Z565,Z6254,Z565,Z565⟩,(R u93 Z1534 93),(R u109 (R u93 Z3151 93) 109),Z5121⟩,⟨⟨(R Z931 u84 84),Z6578,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1943,Z3594,(R (R Z5303 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1198,Z7490,Z1198,Z1198⟩,(R u49 Z2498 49),Z4188⟩,⟨⟨Z465,Z6012,Z465,Z465⟩,⟨(R u20 Z1421 20),Z7762,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u103 Z2832 103),(R Z4986 u112 112)⟩,⟨⟨(R u108 Z611 108),Z6383,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u93 Z1590 93),Z3274,Z5147⟩,⟨⟨(R u20 Z994 20),Z6684,(R u20 Z994 20),(R u20 Z994 20)⟩,Z2133,Z3651,Z5463⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5743 u112 112) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1241 72),Z7559,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u113 Z2521 113),(R Z4356 u120 120)⟩,⟨⟨Z506,Z6068,Z506,Z506⟩,(R u29 Z1473 29),(R u124 Z2987 124),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨Z724,Z6450,Z724,Z724⟩,(R Z1655 u80 80),Z3373,(R (R Z5192 u62 62) u126 126)⟩,⟨⟨Z1042,Z6813,Z1042,Z1042⟩,Z2241,Z3764,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5586 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z6873,Z1135,Z1135⟩,(R u109 Z2321 109),Z3882⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z5858 u62 62) u120 120) u126 126),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,Z7642,Z1357,Z1357⟩,(R u49 Z2589 49),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨Z550,Z6186,Z550,Z550⟩,Z1500,(R u124 (R u108 Z3090 108) 124),Z5101⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1788 u39 39),Z3533,(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5654 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,Z7308,Z1170,Z1170⟩,(R u45 Z2383 45),Z4124⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5980,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1395,Z7692,Z1395,Z1395⟩,(R u113 Z2708 113),(R Z4932 u112 112)⟩,⟨⟨(R u16 Z571 16),Z6272,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u29 Z1556 29),Z3233,(R Z5129 u102 102)⟩,⟨⟨Z936,Z6596,Z936,Z936⟩,(R Z1950 u40 40),Z3614,(R Z5421 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5718 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z7501,Z1203,Z1203⟩,(R u113 Z2508 113),(R Z4236 u112 112)⟩,⟨⟨Z486,Z6020,Z486,Z486⟩,⟨(R u20 Z1430 20),Z7833,(R u20 Z1430 20),(R u20 Z1430 20)⟩,Z2842,(R Z4993 u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6406,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1594 93),Z3317,(R Z5164 u102 102)⟩,⟨⟨(R u20 Z998 20),Z6778,(R u20 Z998 20),(R u20 Z998 20)⟩,(R Z2158 u44 44),Z3707,(R (R Z5477 u102 102) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5749 u120 120),Z247,Z247⟩,⟨(R u93 Z1281 93),Z7573,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2532 49),Z4396⟩,⟨⟨Z510,Z6086,Z510,Z510⟩,(R u93 Z1484 93),Z3018,(R (R (R Z5052 u62 62) u120 120) u126 126)⟩,⟨⟨(R Z772 u80 80),Z6460,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),Z3382,(R Z5218 u120 120)⟩,⟨⟨(R u93 Z1077 93),Z6819,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u124 (R u108 Z2284 108) 124),Z3774,Z5536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5546 u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6829,Z1108,Z1108⟩,(R u45 Z2305 45),Z3829⟩,⟨⟨(R u72 Z275 72),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1316,Z7584,Z1316,Z1316⟩,(R u113 Z2554 113),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z522,Z6130,Z522,Z522⟩,(R u93 Z1489 93),(R u124 Z3032 124),Z5062⟩,⟨⟨(R u16 Z780 16),Z6480,(R u16 Z780 16),(R u16 Z780 16)⟩,(R u113 (R u65 Z1705 65) 113),Z3432,(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5603 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,Z7097,Z1144,Z1144⟩,(R u109 Z2326 109),Z4052⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5871 u62 62) u120 120) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1369,Z7654,Z1369,Z1369⟩,(R u113 Z2612 113),(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z558,Z6212,Z558,Z558⟩,(R u29 Z1506 29),(R u124 Z3096 124),Z5108⟩,⟨⟨Z883,Z6552,Z883,Z883⟩,Z1821,Z3572,(R (R (R Z5283 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5661 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1179,Z7348,Z1179,Z1179⟩,(R u109 (R u103 Z2419 103) 109),Z4138⟩,⟨⟨(R u1 Z408 1),Z5990,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z7719,Z1412,Z1412⟩,(R (R Z2782 u120 120) u126 126),Z4965⟩,⟨⟨Z593,Z6356,Z593,Z593⟩,(R u29 Z1567 29),Z3259,Z5137⟩,⟨⟨(R Z985 u84 84),Z6660,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u104 (R u103 Z2011 103) 104),Z3620,(R (R Z5441 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5734 u120 120),Z141,Z141⟩,⟨(R u20 Z1212 20),Z7511,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u113 Z2513 113),Z4314⟩,⟨⟨Z497,Z6034,Z497,Z497⟩,(R u124 Z1446 124),(R Z2865 u40 40),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨(R u16 Z682 16),Z6414,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u16 Z1625 16),Z3333,(R Z5179 u120 120)⟩,⟨⟨(R u20 Z1003 20),Z6800,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u108 Z2178 108),Z3733,(R (R (R Z5501 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5567 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z6835,Z1117,Z1117⟩,(R u109 Z2313 109),Z3855⟩,⟨⟨(R u72 Z285 72),(R (R (R (R Z5812 u62 62) u102 102) u120 120) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1335,Z7618,Z1335,Z1335⟩,(R u113 Z2558 113),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨Z539,Z6146,Z539,Z539⟩,(R u93 Z1493 93),(R u124 Z3083 124),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨(R u16 Z787 16),Z6494,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1736,Z3472,(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5621 u102 102) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z7166,Z1148,Z1148⟩,(R u45 Z2331 45),Z4066⟩,⟨⟨(R u103 Z344 103),Z5960,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1381,Z7677,Z1381,Z1381⟩,(R u113 Z2616 113),(R Z4912 u102 102)⟩,⟨⟨Z562,Z6242,Z562,Z562⟩,(R u93 Z1529 93),(R u45 (R u29 Z3121 29) 45),Z5114⟩,⟨⟨Z927,Z6560,Z927,Z927⟩,(R (R Z1839 u40 40) u44 44),Z3589,(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5698 u112 112) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z7390,Z1193,Z1193⟩,(R u109 (R u103 Z2423 103) 109),(R Z4176 u120 120)⟩,⟨⟨Z455,Z6006,Z455,Z455⟩,⟨Z1416,Z7740,Z1416,Z1416⟩,Z2796,(R (R Z4977 u62 62) u126 126)⟩,⟨⟨(R u108 Z601 108),Z6378,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u93 Z1581 93),Z3264,(R Z5143 u112 112)⟩,⟨⟨(R u20 Z991 20),Z6672,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u45 Z2084 45),Z3642,Z5458⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5739 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1229,Z7521,Z1229,Z1229⟩,(R u113 Z2517 113),(R Z4336 u102 102)⟩,⟨⟨Z502,Z6058,Z502,Z502⟩,(R u124 Z1455 124),(R u113 Z2934 113),(R (R (R Z5027 u62 62) u102 102) u126 126)⟩,⟨⟨(R Z720 u80 80),Z6430,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1650,Z3352,(R (R (R Z5185 u62 62) u112 112) u126 126)⟩,⟨⟨(R u20 Z1007 20),Z6807,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R Z2212 u44 44),Z3761,(R (R Z5519 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5579 u62 62) u112 112) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,Z6855,Z1132,Z1132⟩,(R u109 Z2317 109),Z3875⟩,⟨⟨Z300,(R (R Z5852 u62 62) u126 126),Z300,Z300⟩,⟨Z1354,Z7626,Z1354,Z1354⟩,(R u49 Z2579 49),(R (R (R Z4616 u62 62) u102 102) u126 126)⟩,⟨⟨Z544,Z6164,Z544,Z544⟩,(R u93 Z1497 93),(R u124 Z3087 124),Z5096⟩,⟨⟨(R u16 Z796 16),Z6510,(R u16 Z796 16),(R u16 Z796 16)⟩,(R Z1762 u100 100),Z3506,(R Z5259 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z7209,Z1164,Z1164⟩,(R u109 Z2362 109),(R Z4104 u112 112)⟩,⟨⟨(R u72 Z385 72),Z5968,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1388,Z7687,Z1388,Z1388⟩,(R u20 Z2647 20),Z4922⟩,⟨⟨(R u16 Z566 16),Z6256,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1553,Z3211,(R Z5123 u120 120)⟩,⟨⟨(R Z932 u84 84),Z6580,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z1945 u40 40),Z3595,(R (R (R Z5305 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5707 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z7495,Z1200,Z1200⟩,(R u49 Z2505 49),Z4194⟩,⟨⟨Z471,Z6014,Z471,Z471⟩,⟨(R u20 Z1424 20),Z7786,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u103 Z2833 103),(R Z4987 u120 120)⟩,⟨⟨(R Z612 u80 80),Z6386,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1591 93),Z3284,(R (R (R Z5155 u62 62) u100 100) u126 126)⟩,⟨⟨(R u20 Z995 20),Z6750,(R u20 Z995 20),(R u20 Z995 20)⟩,Z2136,Z3656,(R (R Z5464 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5745 u62 62) u112 112) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z7560,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u49 Z2525 49),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z507,Z6078,Z507,Z507⟩,(R u29 Z1474 29),(R u124 Z2988 124),(R Z5042 u112 112)⟩,⟨⟨(R u16 Z729 16),Z6454,(R u16 Z729 16),(R u16 Z729 16)⟩,(R Z1656 u80 80),Z3375,Z5208⟩,⟨⟨(R u29 Z1044 29),Z6816,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u124 (R u108 Z2271 108) 124),Z3767,(R Z5527 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5593 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,Z6876,Z1138,Z1138⟩,(R u109 Z2322 109),Z3883⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z5862 u62 62) u126 126),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1358,Z7643,Z1358,Z1358⟩,(R u113 Z2602 113),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨Z551,Z6194,Z551,Z551⟩,(R u29 Z1501 29),(R u124 (R u108 Z3092 108) 124),Z5103⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1789,Z3536,(R (R (R Z5275 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5656,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1171,Z7315,Z1171,Z1171⟩,(R u45 Z2385 45),Z4130⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z5982,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1396,Z7696,Z1396,Z1396⟩,(R u113 Z2720 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z573,Z6274,Z573,Z573⟩,(R u29 Z1557 29),Z3234,Z5131⟩,⟨⟨(R u20 Z941 20),Z6600,(R u20 Z941 20),(R u20 Z941 20)⟩,(R u104 (R u103 Z2004 103) 104),Z3615,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5719 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1205,Z7502,Z1205,Z1205⟩,(R u113 Z2509 113),(R Z4240 u120 120)⟩,⟨⟨Z488,Z6022,Z488,Z488⟩,⟨Z1440,Z7835,Z1440,Z1440⟩,Z2844,(R Z4997 u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6407,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1595 93),Z3319,Z5172⟩,⟨⟨(R u20 Z999 20),Z6793,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u108 Z2164 108),Z3708,(R (R (R Z5479 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨Z267,(R (R Z5752 u62 62) u126 126),Z267,Z267⟩,⟨(R u93 Z1286 93),Z7576,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2549 113),(R Z4402 u112 112)⟩,⟨⟨Z511,Z6090,Z511,Z511⟩,(R u93 Z1485 93),(R Z3023 u60 60),(R Z5053 u120 120)⟩,⟨⟨(R Z773 u80 80),Z6470,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),Z3384,(R (R Z5220 u62 62) u126 126)⟩,⟨⟨(R u93 Z1083 93),Z6820,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u108 (R Z2290 u100 100) 108) u112 112),Z3820,(R Z5537 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z6830,Z1111,Z1111⟩,(R u45 Z2306 45),Z3830⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5800 u62 62) u102 102) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1323,Z7586,Z1323,Z1323⟩,(R u113 Z2555 113),(R Z4536 u112 112)⟩,⟨⟨Z525,Z6132,Z525,Z525⟩,(R u93 Z1490 93),(R u124 Z3035 124),(R Z5064 u102 102)⟩,⟨⟨(R u16 Z781 16),Z6482,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1712,Z3452,(R (R Z5233 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5604 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,Z7132,Z1145,Z1145⟩,(R u109 Z2328 109),Z4054⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5954,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1370,Z7655,Z1370,Z1370⟩,(R u113 Z2613 113),Z4904⟩,⟨⟨Z559,Z6214,Z559,Z559⟩,(R u29 Z1508 29),(R u124 (R u108 Z3097 108) 124),Z5109⟩,⟨⟨(R u20 Z894 20),Z6554,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1822,Z3574,(R Z5294 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,Z7356,Z1180,Z1180⟩,(R u109 Z2420 109),Z4148⟩,⟨⟨(R u65 Z434 65),Z5992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z7722,Z1413,Z1413⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4967⟩,⟨⟨Z594,Z6358,Z594,Z594⟩,(R u29 Z1568 29),Z3260,(R Z5139 u102 102)⟩,⟨⟨(R Z986 u84 84),Z6662,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u104 (R u103 Z2013 103) 104),Z3633,Z5443⟩⟩,⟨⟨⟨(R u20 Z151 20),(R (R Z5736 u62 62) u126 126),(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u20 Z1214 20),Z7516,(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u113 Z2514 113),Z4316⟩,⟨⟨Z498,Z6046,Z498,Z498⟩,(R u124 Z1449 124),(R Z2866 u40 40),Z5011⟩,⟨⟨Z696,Z6416,Z696,Z696⟩,Z1628,Z3335,(R (R Z5181 u62 62) u126 126)⟩,⟨⟨(R u20 Z1004 20),Z6801,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2187,Z3756,(R (R (R Z5504 u62 62) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5572 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z6838,Z1119,Z1119⟩,(R u109 Z2314 109),Z3861⟩,⟨⟨(R u72 Z287 72),(R (R (R Z5816 u62 62) u102 102) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1344,Z7621,Z1344,Z1344⟩,Z2575,(R Z4593 u102 102)⟩,⟨⟨Z541,Z6148,Z541,Z541⟩,(R u93 Z1494 93),(R u124 (R u108 Z3084 108) 124),Z5072⟩,⟨⟨(R u16 Z789 16),Z6496,(R u16 Z789 16),(R u16 Z789 16)⟩,(R (R Z1759 u100 100) u102 102),Z3495,Z5247⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5623 u62 62) u102 102) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z7187,Z1154,Z1154⟩,(R u45 Z2333 45),Z4068⟩,⟨⟨(R u103 Z346 103),Z5962,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1382,Z7680,Z1382,Z1382⟩,(R u113 Z2617 113),(R Z4916 u112 112)⟩,⟨⟨Z563,Z6243,Z563,Z563⟩,(R u93 Z1531 93),(R u109 (R u93 Z3147 93) 109),(R Z5118 u102 102)⟩,⟨⟨Z929,Z6564,Z929,Z929⟩,(R u109 (R u103 Z1912 103) 109),Z3591,(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1195,Z7391,Z1195,Z1195⟩,(R u109 Z2424 109),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨Z459,Z6008,Z459,Z459⟩,⟨(R u20 Z1418 20),Z7758,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R Z2810 u39 39),Z4978⟩,⟨⟨Z605,Z6380,Z605,Z605⟩,(R u93 Z1582 93),Z3272,(R Z5144 u120 120)⟩,⟨⟨(R u20 Z992 20),Z6674,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u109 Z2110 109),Z3644,(R Z5459 u112 112)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5741 u62 62) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u72 Z1230 72),Z7552,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u113 Z2518 113),(R Z4350 u112 112)⟩,⟨⟨Z503,Z6062,Z503,Z503⟩,(R u124 Z1458 124),Z2942,(R Z5028 u102 102)⟩,⟨⟨(R Z721 u80 80),Z6434,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1653 u80 80),Z3359,(R (R (R Z5188 u62 62) u120 120) u126 126)⟩,⟨⟨(R u20 Z1008 20),Z6808,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u108 Z2223 108),Z3762,Z5521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5580 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z6869,Z1133,Z1133⟩,(R u109 Z2319 109),Z3880⟩,⟨⟨(R Z321 u8 8),(R (R Z5853 u112 112) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1355,Z7637,Z1355,Z1355⟩,(R u49 Z2586 49),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨Z545,Z6178,Z545,Z545⟩,(R u93 Z1498 93),(R u124 (R u108 Z3088 108) 124),(R Z5097 u112 112)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6512,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,Z1765,Z3527,Z5262⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5648 u62 62) u120 120) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z7285,Z1167,Z1167⟩,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5974,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1391,Z7688,Z1391,Z1391⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),Z4923⟩,⟨⟨Z567,Z6260,Z567,Z567⟩,(R u29 Z1554 29),Z3216,(R (R Z5125 u62 62) u126 126)⟩,⟨⟨(R Z933 u84 84),Z6582,(R Z933 u84 84),(R Z933 u84 84)⟩,(R Z1947 u40 40),Z3596,(R (R (R Z5308 u62 62) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z7496,Z1201,Z1201⟩,(R u113 Z2506 113),Z4200⟩,⟨⟨Z476,Z6016,Z476,Z476⟩,⟨Z1425,Z7789,Z1425,Z1425⟩,(R Z2835 u120 120),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1592 93),(R u124 Z3297 124),(R Z5158 u102 102)⟩,⟨⟨(R u20 Z996 20),Z6763,(R u20 Z996 20),(R u20 Z996 20)⟩,Z2156,Z3672,(R (R (R Z5471 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5746 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z7567,Z1254,Z1254⟩,(R u49 Z2528 49),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨Z508,Z6080,Z508,Z508⟩,(R u29 Z1477 29),(R Z2997 u126 126),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨Z750,Z6456,Z750,Z750⟩,(R Z1657 u80 80),Z3376,Z5216⟩,⟨⟨(R u93 Z1070 93),Z6817,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u108 Z2272 108),Z3769,(R (R Z5530 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5599 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z6877,Z1140,Z1140⟩,(R u109 Z2323 109),Z3884⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R (R (R Z5864 u62 62) u112 112) u120 120) u126 126),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1359,Z7646,Z1359,Z1359⟩,(R u113 Z2603 113),(R (R (R Z4714 u62 62) u120 120) u126 126)⟩,⟨⟨Z554,Z6198,Z554,Z554⟩,(R u29 Z1502 29),(R u124 Z3093 124),Z5104⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6546,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z1809 103),Z3538,(R Z5278 u102 102)⟩⟩,⟨⟨⟨Z87,Z5657,Z87,Z87⟩,⟨Z1172,Z7332,Z1172,Z1172⟩,(R u45 Z2386 45),Z4132⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z5984,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1407,Z7699,Z1407,Z1407⟩,Z2734,Z4954⟩,⟨⟨(R u16 Z576 16),Z6350,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u29 Z1564 29),Z3235,Z5132⟩,⟨⟨Z962,Z6654,Z962,Z962⟩,(R u104 (R u103 Z2008 103) 104),Z3617,(R Z5427 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5723 u62 62) u102 102) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1206 20),Z7503,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u113 Z2510 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z491,Z6024,Z491,Z491⟩,⟨Z1442,Z7836,Z1442,Z1442⟩,Z2862,(R Z4998 u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6410,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1606,Z3320,(R Z5174 u120 120)⟩,⟨⟨(R u20 Z1000 20),Z6794,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u108 Z2173 108),Z3718,(R (R Z5492 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),Z7577,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2550 113),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z512,Z6118,Z512,Z512⟩,(R u93 Z1486 93),(R u124 Z3026 124),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨(R Z774 u80 80),Z6472,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z3385,Z5223⟩,⟨⟨Z1091,Z6823,Z1091,Z1091⟩,(R u45 Z2299 45),Z3821,(R (R Z5540 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17170 ok17170)
