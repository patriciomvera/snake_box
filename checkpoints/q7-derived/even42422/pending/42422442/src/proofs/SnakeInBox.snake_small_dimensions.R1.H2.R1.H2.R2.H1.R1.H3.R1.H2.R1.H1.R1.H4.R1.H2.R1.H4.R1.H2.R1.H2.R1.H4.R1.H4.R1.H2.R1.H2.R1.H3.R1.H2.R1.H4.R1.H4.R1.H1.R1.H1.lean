import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s34868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 123157516910646) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 954875276826361932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831))) (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (node (lf 385065) (lf 7822230222052832739358) (lf 385065) (lf 385065)) (node (lf 8117504253868195217548) (lf 1130485979371716622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 108861181181966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645083369476) (lf 878307491728326696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 9371864816135868874792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 936839992360697894) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365782) (lf 135250937036836) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1400995) (lf 95668115193886) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9298023799943902789678) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 1130538760359821392) (lf 193520556818524) (lf 193520556818524)) (node (lf 3482023) (lf 1153035867104346182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 13690847308) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532530700077006856) (lf 1130493675550572552) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638012073) (lf 7674512144379207122956) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 11677491246) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1144001175227056158) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 1062934733740933134) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753462198480) (lf 7674728321559367811092) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10256777044239291965446) (lf 900814494413422636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639145) (lf 8264925065921484406828) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608356753915930) (lf 16845832248) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 127554489745446) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 105564391079976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 819754093462863924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163)) (node (lf 3293463) (lf 130857453863016) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 138553498501216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 1130533257969762312) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429720636300764741676) (lf 8560117989505461846028) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5301854223) (lf 13691543628) (lf 5301854223) (lf 5301854223)) (node (lf 134702859460757) (lf 783718699374067752) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 91269531746326) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551422750854) (lf 107214061289518) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1062957274601717828) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8707800052675719594040) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96218610196615) (lf 116559775957036) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 9372080995515052818484) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 9076428662987640897544) (lf 7047258149) (lf 7047258149)) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 7084324430306089467934) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 891797947766325260) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 9076842996352382992396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435940873) (lf 16912449603) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957927) (lf 9371765736944066543656) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 16845668388) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 109962102161480) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 810743595673223214) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 1071965573368102982) (lf 6510338127) (lf 6510338127)) (node (lf 17249067233) (lf 9002902928456405270596) (lf 17249067233) (lf 17249067233))) (node (node (lf 57727112241189) (lf 100067638165556) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1153011673687425032) (lf 15369543845) (lf 15369543845)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 112163071557696) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 1144031961552699470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 9002947931467330224136) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520453) (lf 3473791) (lf 11342520453) (lf 11342520453)) (node (lf 532525) (lf 9297978755151535980574) (lf 532525) (lf 532525)) (node (lf 8707854109071898083468) (lf 1130494775464869902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936173) (lf 127552879132686) (lf 17248936173) (lf 17248936173))) (node (node (lf 12147925125) (lf 107213658636328) (lf 12147925125) (lf 12147925125)) (node (lf 4362543159) (lf 9298113868637915480104) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1044926383417786406) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050110474928310) (lf 7674674288259443916838) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88253503491431971867082756) (lf 109961766567966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 954858784151945262) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 16846225512) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 134153707094086) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1130504670667014152) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 82472767504396) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 12080144436) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025198314593337364) (lf 9372080983420424912926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 1130538755930636302) (lf 5436465225) (lf 5436465225)) (node (lf 111830139851395719213236274) (lf 9002947938064399990804) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 7379508371979579588652) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 135251071254566) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 116559507521576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559293) (lf 7527136372163099492404) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 130857722298476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 6420223629252828135454) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1130538755527983112) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 107761535320076) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911371) (lf 1597518) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 6715425583125804515368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1130534358420930582) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 7674728322658879438870) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1515671) (lf 819754099167117364) (lf 1515671) (lf 1515671)) (node (lf 1564827) (lf 9371810775139363586092) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1130537660042870852) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 129754720993336) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100617059360903) (lf 139649520484396) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 6789041405042750504968) (lf 7852564549) (lf 7852564549)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3359091) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 9371720695450234617886) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 10403020812) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 6125057700878335901710) (lf 1957999) (lf 1957999))) (node (node (lf 663565) (lf 17047249022) (lf 663565) (lf 663565)) (node (lf 135802102669463) (lf 9298023796645367906344) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1130533259848810532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800631) (lf 9002758795676143108132) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546511) (lf 1144024269602144328) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 7084369475098456277038) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1130538759688732742) (lf 8523604055) (lf 8523604055)) (node (lf 17249050817) (lf 9002947964452679057476) (lf 17249050817) (lf 17249050817))) (node (node (lf 31338833174537) (lf 12080234548) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 1008911876090347584) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 8560036922513145774088) (lf 7986815079) (lf 7986815079)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 123158187999296) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 129752774959212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 135249057988616) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 61028197556295) (lf 1130511268139532302) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248936145) (lf 135249460641806) (lf 17248936145) (lf 17248936145))) (node (node (lf 954862087049461892) (lf 1135014319756378152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 9298167911833444024360) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 1071947981182058534) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815033) (lf 9076626837863919976486) (lf 7986815033) (lf 7986815033))) (node (node (lf 88255274414894044026257412) (lf 117658348077086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 1144009971320078382) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 16846323828) (lf 17248821457) (lf 17248821457)) (node (lf 3375377) (lf 129756331606096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 15033172046) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 1130512367248523272) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 9076536751577721241612) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 13087719478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 7084324435803647606824) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 1130511268542185492) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 130851816718356) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 1135001675037114412) (lf 14429642887) (lf 14429642887)) (node (lf 499739) (lf 8264952087519248678956) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 140754334187576) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 7674728341350577111096) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130538762373087342) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 17181818990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 7379454321087469649950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 9002947933666353479692) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95667109314694) (lf 14362001443) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 7822230227550390878248) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1130494776941264932) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 9002947939163911618582) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416360585) (lf 900827140072210486) (lf 12416360585) (lf 12416360585)) (node (lf 2056371) (lf 9371846803936382615596) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 936857584546742342) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 17181376568) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707362447522) (lf 109962840309806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 9371900852629469298742) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1152999579059339272) (lf 16443580645) (lf 16443580645)) (lf 3211577))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 7379481342685233922078) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 1062934733606715404) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584176538450182222) (lf 8560036925811680657422) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1543675923) (lf 878297595452440606) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7822320299542938452008) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1130538757407031332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 8707691955289546227748) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581215) (lf 139651063988302) (lf 1581215) (lf 1581215)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1044949473161969744) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 130855037943876) (lf 3187075) (lf 3187075))) (node (node (lf 2751766537) (lf 138550545711156) (lf 2751766537) (lf 2751766537)) (node (lf 98530627489893313900199942) (lf 9371900858127027437632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 101164197019656) (lf 7449927751) (lf 7449927751)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 13422411848) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 1130481580922486792) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 7674485122781442850828) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 11544059948) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 954849988058923038) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 10403037198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248886993) (lf 90169885884436) (lf 17248886993) (lf 17248886993))) (node (node (lf 10256632915856606773254) (lf 810742501865848876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107974313) (lf 7379481350381815316524) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 140754334040102) (lf 761939) (lf 761939)) (node (lf 206716105719864) (lf 114360350015526) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 99517145063557) (lf 94569274638376) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 9371954891426951331886) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 2097403) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 17181573200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 139652204838996) (lf 3020201997) (lf 3020201997)) (node (lf 936859236700815496) (lf 16845438984) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478765) (lf 8707610877302113878028) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301723147) (lf 13087801408) (lf 5301723147) (lf 5301723147)) (node (lf 134702591025317) (lf 9371720700947792756776) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1130537656821645332) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 1153055654958497812) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 878307492130979886) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 7822239236948668891180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1130517868833275972) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 108863999754296) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811084653856798556166) (lf 105564659515436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 6789032397843495747592) (lf 1876069) (lf 1876069)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 3154436111) (lf 9297915704756752678942) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 1130494775330652172) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484301) (lf 129751768203276) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739465) (lf 15033720928) (lf 1006739465) (lf 1006739465)) (node (lf 34638307581975) (lf 7527091329569755938856) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262509879364) (lf 1130511269615927332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135041812513849524) (lf 130851950936086) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 954857684640317484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 1044943975603830854) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1153055657374416952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 117659421818926) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 7527172407557188288576) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 3154485289) (lf 9297942726354516951070) (lf 3154485289) (lf 3154485289)) (node (lf 130306960629957) (lf 1130537656284774412) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 101164599672846) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 918826688195428392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617996332616565440534) (lf 882796796832153638) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323415) (lf 114360215797796) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 864786791201767470) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1130534362313244752) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 112162400469046) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 963880277192065096) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 9002893888271801679880) (lf 6912794663) (lf 6912794663)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 101716168335525) (lf 138550679928886) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 963882476215320652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 9076689871766028861448) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205152082650513412) (lf 3359103) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532527) (lf 9297969747952281223198) (lf 532527) (lf 532527)) (node (lf 8707800064226900869260) (lf 738675560569667598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 114358739402766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147925139) (lf 900827139132686376) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 963862685006020648) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1130517866820010022) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280365750) (lf 17181212708) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9371810776238875213870) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 140751448268880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 747682759421771784) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 81373255860236) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167751181) (lf 13087653934) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 9298113863140357341214) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 1071941932995690510) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753462165712) (lf 107762072190996) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10671546515) (lf 900814488306475052) (lf 10671546515) (lf 10671546515)) (node (lf 106115288703145) (lf 9371729710346070769708) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 1044936279022436408) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 129753513033766) (lf 1007731) (lf 1007731))) (node (node (lf 125905692565637) (lf 109962437656616) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575609) (lf 7822239241346715402292) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131)) (node (lf 3326231) (lf 134155988795496) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 139653010145376) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845393964) (lf 8707691942095406694412) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5301985295) (lf 13690830915) (lf 5301985295) (lf 5301985295)) (node (lf 134702322458773) (lf 7895990182247599030312) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718215763) (lf 1130517865746268182) (lf 7718215763) (lf 7718215763)) (node (lf 7852433461) (lf 7674674279463350894614) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237141) (lf 1008913530592428078) (lf 1237141) (lf 1237141)) (node (lf 2056381) (lf 7822284272944942678060) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130533261996294212) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 8781587028970692018232) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 117659287601196) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336097181701) (lf 7379562420672666271798) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 1152998479547695112) (lf 7852630117) (lf 7852630117)) (lf 3260711))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 1130512367516958732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1153049057351761932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 663567) (lf 16913031292) (lf 663567) (lf 663567)) (node (lf 135802102669491) (lf 7379562412976084877352) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1044925283906158628) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800691) (lf 91270471270436) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960965571011592206) (lf 109964249645128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 7822230230848925761582) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1130534361642156102) (lf 8523620447) (lf 8523620447)) (node (lf 17249067201) (lf 114362363281476) (lf 17249067201) (lf 17249067201))) (node (node (lf 3825541159) (lf 105565196386356) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 9298077853035035983936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 6789149491433807593480) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 12885540928) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 9298167936022699835476) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9076734907762302648328) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004101) (lf 3506559) (lf 13490004101) (lf 13490004101)) (node (lf 532521) (lf 9371765731446508404766) (lf 532521) (lf 532521)) (node (lf 61028331806791) (lf 828747553117241358) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960209) (lf 129751902421006) (lf 16040960209) (lf 16040960209))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 3825655849) (lf 9371900844932887904296) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 1130531060959739942) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372058511608756486326) (lf 101166210285606) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044227608610) (lf 112160789856286) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 963865983540903982) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 15838961772) (lf 17248821471) (lf 17248821471)) (node (lf 3260681) (lf 135253218738246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 139651667968076) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 882790748243132424) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 8707538819708075819020) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159649513604) (lf 13087703092) (lf 112159649513604) (lf 112159649513604)) (node (lf 101716973740197) (lf 6420241649148895789096) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 140754333843470) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 1153035863748902932) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 94568939372588) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495992488) (lf 7527082324569524437036) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 17181229094) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 117659019165736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 864790089736650804) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 135255768875116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 6641584558137745408030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 140747891343368) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 108861046964236) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911367) (lf 14228414548) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7084360464600666636328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 1107970730551590934) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 107762206408726) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416376969) (lf 864790088998453300) (lf 12416376969) (lf 12416376969)) (node (lf 2056383) (lf 7527172396562072010796) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 1130538759554515012) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 130854232637496) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 8265006136212335362102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517)) (lf 3326257))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 6641611579735509680158) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 16845471756) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 90169483231246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 663561) (lf 878294296917508126) (lf 663561) (lf 663561)) (node (lf 100617327796375) (lf 9371810772940340330536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 1071946881670430756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 1153012775078117412) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095695) (lf 112163272900684) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 7379517380278345973806) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 140754334302278) (lf 6376054815) (lf 6376054815)) (node (lf 17248821441) (lf 9076734940747651481668) (lf 17248821441) (lf 17248821441))) (node (node (lf 57728185999399) (lf 116560312827956) (lf 57728185999399) (lf 57728185999399)) (node (lf 47834058006599) (lf 1135012667535769664) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 9002758780282980319240) (lf 7047274567) (lf 7047274567)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 138551351017536) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 698134917183275016) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 17180983304) (lf 7047028777) (lf 7047028777))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 9371810767442782191646) (lf 12148170899) (lf 12148170899)) (node (lf 61029271330887) (lf 891797947900542990) (lf 61029271330887) (lf 61029271330887)) (node (lf 17248919785) (lf 17181032462) (lf 17248919785) (lf 17248919785))) (node (node (lf 1237015) (lf 1144006672784883747) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 9371954888128416448552) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553853078) (lf 1130534359494672422) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852597305) (lf 1153022670817132582) (lf 7852597305) (lf 7852597305))) (node (node (lf 99517413531813) (lf 123155906297886) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 9371900848231422787630) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 16510050422) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 130855843250256) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 16912449614) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 936833943771676680) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1153011673955860492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112161729912964) (lf 12885426211) (lf 112161729912964) (lf 112161729912964)) (node (lf 103916265447589) (lf 7379472340983537303592) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502292552) (lf 1130517865612050452) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 1144008874291871788) (lf 14429905047) (lf 14429905047)) (node (lf 1007677) (lf 9297969755648862617644) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 891820488761327684) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 107764488110136) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 7822320306140008218676) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 140754334679156) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 135256305746036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 7527028273677414498334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484325) (lf 9076734909961325903884) (lf 16980484325) (lf 16980484325))) (node (node (lf 95668115988618) (lf 14362632278) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772698647) (lf 8264952085320225423400) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 828752501791981604) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 1153035863883120662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1515657) (lf 963877534855512118) (lf 1515657) (lf 1515657)) (node (lf 1400987) (lf 918828887218683948) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130517868967493702) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106302) (lf 1153049060304551992) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486285992611741450374) (lf 112161863598126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 8265105215404137693238) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 783713201815928862) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 1130533258238197772) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538450182190) (lf 1153012773601722382) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3422740499) (lf 1008895937332641822) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 7896107275837910876200) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 140748495478820) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 9076626836764408348708) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843359) (lf 1135023667417153620) (lf 1843359) (lf 1843359)) (node (lf 16980091053) (lf 9371765740242601426990) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1130531063778312272) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139))) (node (node (lf 7046766629) (lf 139650057355316) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 9371909865326282195008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 123158724870216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 1130484879457419272) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 78074720927756) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 11543273516) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 963857187447881758) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 16845488142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153052362330144976) (lf 91269397528596) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10256777031044682629126) (lf 819749701120606252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1130511270958104632) (lf 761931) (lf 761931)) (node (lf 206715971502136) (lf 8560226090190170095654) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 125906229469349) (lf 95668786282536) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1062977065811017832) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 1153052360450097232) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 123159664394326) (lf 7315234853) (lf 7315234853)) (node (lf 8560226109437932765320) (lf 1044920334828765192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930162339885) (lf 7231952416195958210572) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 2080497671) (lf 13423108168) (lf 2080497671) (lf 2080497671)) (node (lf 134702591025301) (lf 6715398561528040243240) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 1130494776001740822) (lf 15101206729) (lf 15101206729)) (node (lf 7852679221) (lf 90170020102166) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532423) (lf 900815593925050414) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 7896026213243641315372) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 13154607172) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 1153030368606601272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811120682653817520134) (lf 109962706092076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 9371702681051725103134) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1130504670935449612) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 134149814779916) (lf 16980484269) (lf 16980484269))) (node (node (lf 122893) (lf 15033172035) (lf 122893) (lf 122893)) (node (lf 65424633159703) (lf 819747496393097256) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 891802896575283236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1103514964915290292) (lf 134150485868566) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302683) (lf 1008913531800387648) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 1008900880974069804) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 1130531063107223622) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249067261) (lf 1153056756886061112) (lf 17249067261) (lf 17249067261))) (node (node (lf 2751782949) (lf 123156980039726) (lf 2751782949) (lf 2751782949)) (node (lf 117111747289221) (lf 900825483825446976) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 4362461229) (lf 9371729702649489375262) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 1130538755796418572) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 9076626824669780443150) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7822338313941447966760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 1130511269750145062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310323383) (lf 127554355527716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 1098992666072973339) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))) (node (node (lf 3825541129) (lf 12214452278) (lf 3825541129) (lf 3825541129)) (node (lf 118210990497927) (lf 1135017065582280776) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 9076680864566774104072) (lf 16040927463) (lf 16040927463)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 139650191573046) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 1144026463994495052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 114358336749576) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 4362444841) (lf 9371756724247253647390) (lf 4362444841) (lf 4362444841)) (node (lf 8707854109071898132620) (lf 1130493675953225742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 8560226076996030562318) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408787) (lf 918841537642201128) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 1008898681950814248) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 11141341222) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280234678) (lf 1153049058962374692) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351717) (lf 100066161770526) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 900815588220796974) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 140754334384208) (lf 193520556818512) (lf 193520556818512)) (node (lf 3383707) (lf 129755660517446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 117661435084876) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 1130494775062216712) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 8707529812508821061644) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 12080021539) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 9371900839435329765406) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465229) (lf 1130534357884059662) (lf 5436465229) (lf 5436465229)) (node (lf 140753327947984) (lf 108861583835156) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 12282159251) (lf 900827139401121836) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 6715425585324827770924) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 1130531062167699512) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 130853024677926) (lf 2072827) (lf 2072827))) (node (node (lf 125906229436549) (lf 112161460944936) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 8264961099116549947444) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 1108013062084804712) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 135255500439656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 139654889193596) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1130537656016338952) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944442740780) (lf 9076626823570268815372) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 43432789794823) (lf 13691805772) (lf 43432789794823) (lf 43432789794823)) (node (lf 6936804533563976614036) (lf 8264925063722461151272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 16845553686) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 101165136543766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659209) (lf 1135014320159031342) (lf 10134659209) (lf 10134659209)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1071964473856475204) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 9002947957855609290808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100616656707719) (lf 123156845821996) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943860034904130) (lf 7527136373262611120182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 6051171642093026263048) (lf 7315693637) (lf 7315693637)) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 774706002561171486) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 936833944040112140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 81373390077966) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 106505) (lf 17046986878) (lf 106505) (lf 106505)) (node (lf 101717107859607) (lf 7822284270745919422504) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1130531060825522212) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 8560036937906308562980) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 8264952088618760306734) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1130537660177088582) (lf 6510338079) (lf 6510338079)) (node (lf 141304358772929) (lf 8560226106682844512324) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 2751782921) (lf 109963242962996) (lf 2751782921) (lf 2751782921)) (node (lf 8412670170696942895236) (lf 9371864829330008408128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7674593206973476683784) (lf 1892455) (lf 1892455)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 116561118134336) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120453701) (lf 85221681618958) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490266249) (lf 3539327) (lf 13490266249) (lf 13490266249)) (node (lf 1369129474180087848) (lf 864777995108745246) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 44535523106831) (lf 1130504671069667342) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936169) (lf 130851414065166) (lf 17248936169) (lf 17248936169))) (node (node (lf 14295670933) (lf 1008898686447255592) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542185) (lf 8265105207707556298792) (lf 35737953542185) (lf 35737953542185)) (node (lf 999917328870719638) (lf 1062940781927301158) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913385) (lf 8560118003799113007142) (lf 7986913385) (lf 7986913385))) (node (node (lf 88255274378863047984037892) (lf 10603839518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 1008901980485697582) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 16846258284) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 17181491270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 14227767374) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 1130511267736879112) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 90169349013516) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 6641602578033813061672) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 1130493676355878932) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 127553281785876) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429708439) (lf 107213927071788) (lf 14429708439) (lf 14429708439)) (node (lf 516157) (lf 810742496161595436) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1107986673805738040) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 1153049059096592422) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 123156577386536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 7822284277342989189172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 140754334613612) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 17181802604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674276) (lf 6715371534432717832222) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 140754333794312) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 114358605185036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 14227767363) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 7379508369780556333096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1130538756467507222) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 108861718052886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220745) (lf 954870335466537012) (lf 1220745) (lf 1220745)) (node (lf 1466539) (lf 900814488709169196) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 140750642962500) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 134152767569976) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338427527) (lf 100067235512366) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 9298023804341949300790) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 78074452492296) (lf 6778560549) (lf 6778560549)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 6715398556030482104350) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 1044920335097200652) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 7305658328797149446158) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1225023080049508360) (lf 774708756708950046) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135801968418983) (lf 7527172394363048755240) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 1130534359360454692) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 65428660084791) (lf 101166076067876) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14966579343) (lf 116561319460942) (lf 14966579343) (lf 14966579343)) (node (lf 16980123837) (lf 819750794927980590) (lf 16980123837) (lf 16980123837)) (node (lf 8523604047) (lf 13959913552) (lf 8523604047) (lf 8523604047)) (node (lf 1157564759124213952) (lf 127556503011396) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 57727112241161) (lf 117659824472116) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435608825863) (lf 1144019866924728384) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 139650862661696) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 1130480481410842632) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 1153049057083326472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476770955) (lf 11275624488) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 900806792127774750) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 1130512367651176462) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906709713) (lf 1153052356020912142) (lf 15906709713) (lf 15906709713))) (node (node (lf 47830836371463) (lf 783720904101576748) (lf 47830836371463) (lf 47830836371463)) (node (lf 11511056563710617616424) (lf 9372080988917983051816) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076798001593970114710) (lf 1130537658029604902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716105818216) (lf 107763280150566) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 95119098552453) (lf 138549069316126) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 9371909855430677545006) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 16846340214) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 134154378182736) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 17046683726) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1130517864806744072) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7674593209172499939340) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 774711500119310376) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 16845537300) (lf 123709085556937) (lf 123709085556937)) (node (lf 16309182643) (lf 135249863294996) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 810743601377476654) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 7084369473998944649260) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 1130512371275055172) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 8707746009480191049784) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 954862082686828596) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 140754334695542) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 17181868148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 756691604051656734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710789) (lf 1130493675819008012) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 1153035863212032012) (lf 15906676941) (lf 15906676941))) (node (node (lf 95668115988614) (lf 14362001475) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424767508519) (lf 9297969753449839362088) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1130504672546062372) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 127553416003606) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101165137297544) (lf 1144021519950659638) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056363) (lf 8265060173910305767468) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 13288824902) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 9003083065844430651448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322021408760414342) (lf 11677581358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 9371954895824997842998) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 82472499068936) (lf 15638241445) (lf 15638241445)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 7895990176750040891422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 1071941932861472780) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 7305739393590442262542) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9298059825442386935848) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 828753601303609382) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 107763145932836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 1144031966183538774) (lf 1843393) (lf 1843393)) (node (lf 1135012671898681516) (lf 7379562416274619760686) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114603743) (lf 1130533262801600592) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847))) (node (node (lf 31338833158153) (lf 105565330604086) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 9371954901322555981888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 7674728314962298044424) (lf 7986798663) (lf 7986798663)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 1130485978969063432) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 9076437672385918910476) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 13087637548) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1008893184392675358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 1044920335231418382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753462198504) (lf 7674674278363839266836) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10256777044239291965458) (lf 864785697394393132) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 106115288719529) (lf 783720898397323308) (lf 106115288719529) (lf 106115288719529)) (node (lf 778315) (lf 1130512370469748792) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 9002947947960004640806) (lf 2056315) (lf 2056315))) (node (node (lf 125905424130181) (lf 98967321215016) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 7379517383576880857140) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 9076897076931306881104) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 138552827412566) (lf 7315234829) (lf 7315234829)) (node (lf 1044945627757707400) (lf 1130531058946473992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 7674674273965792755724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301723143) (lf 13422362691) (lf 5301723143) (lf 5301723143)) (node (lf 103915996881045) (lf 7084333443002902364200) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1130504671606538262) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389566549) (lf 8707601875600417259542) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782210711) (lf 900827139535339566) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 8264961094718503436332) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 16845930564) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 114361557975096) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 7449600047) (lf 6420241643651337650206) (lf 7449600047) (lf 7449600047)) (node (lf 59928820162573) (lf 882790748511567884) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 135249326424076) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435940877) (lf 15033983072) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855654) (lf 7896026211044618059816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 1130512369127571492) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 135249997512726) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 1144019866924638272) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1062958374113345606) (lf 1826911) (lf 1826911)) (node (lf 141304359002337) (lf 7674737355146901635140) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31338833174565) (lf 138550143057966) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 9371846814931498893376) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385069) (lf 7084360459103108497438) (lf 385069) (lf 385069)) (node (lf 130305886822541) (lf 140754333827084) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7674728318260832927758) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 878297596123529256) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7896125290236420390952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248573974) (lf 891803996086911014) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310192311) (lf 129753378816036) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 92369580261406) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1098992666543030352) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 9002947965552190685254) (lf 3416479) (lf 3416479))) (node (node (lf 7046897705) (lf 116560447045686) (lf 7046897705) (lf 7046897705)) (node (lf 127007083520135) (lf 1144024264971239496) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 7674737322161552801800) (lf 16577798375) (lf 16577798375)) (lf 3342663))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 109964048269376) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004103) (lf 3441023) (lf 13490004103) (lf 13490004103)) (node (lf 368681) (lf 819741998834958366) (lf 368681) (lf 368681)) (node (lf 8707854107422429315212) (lf 747682759824424974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960233) (lf 1153035863346249742) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283283) (lf 92364211552291) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 8265096200508301541416) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 16845684774) (lf 122609976533143) (lf 122609976533143)) (node (lf 1112522164304265398) (lf 1153055656032239652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078370853) (lf 105563719991326) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 15570526312) (lf 193520556802128) (lf 193520556802128)) (node (lf 3178761) (lf 130855172161606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 123158993305676) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 828747552714588168) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 7674521151578461880332) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552835717) (lf 12080930868) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 9371909846634584522782) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 1130537656418992142) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913395) (lf 114359142055956) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 918828892922937388) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 7084360466799689891884) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 1130533261190987832) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 134151559610406) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 11274928168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 7379562419573154644020) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1071986464089030764) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 17181769832) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 6346436652957855711262) (lf 130304812884133) (lf 130304812884133)) (node (lf 99740291179273090748661770) (lf 1107970729612066824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484331) (lf 7674728317161321299980) (lf 16980484331) (lf 16980484331))) (node (node (lf 43433863667727) (lf 639043) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 9371729708147047514152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 1130531059885998102) (lf 5839151123) (lf 5839151123)) (node (lf 139104664576213) (lf 9076626829067826954262) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237129) (lf 1144009973803499566) (lf 1237129) (lf 1237129)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1130534361507938372) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 127555697705016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875314855) (lf 138550008840236) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 864791189248278582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 6124958618387998687240) (lf 7315693605) (lf 7315693605)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 8264916051025648255006) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 1130517865075179532) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 82472901722126) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5435924489) (lf 17046683715) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669479) (lf 8265006128515753967656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1062939682415673380) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800663) (lf 8707610890496253411364) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613777399822) (lf 1144024267454660680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 9371756733043346669614) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1107994370387132486) (lf 6376054863) (lf 6376054863)) (node (lf 17249050849) (lf 8707800059272789360708) (lf 17249050849) (lf 17249050849))) (node (node (lf 7046766631) (lf 112162266251316) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 954868679756595264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 117660629778496) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 137999849668635) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812293645844612) (lf 10940039198) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 882790748645785614) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040927441) (lf 134149948997646) (lf 16040927441) (lf 16040927441))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 9371909852132142661672) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 1130533259983028262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913337) (lf 9002839861568947552294) (lf 7986913337) (lf 7986913337))) (node (node (lf 88255274414891845003001860) (lf 116558836432926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 1135002771931119662) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 16846274670) (lf 17248821469) (lf 17248821469)) (node (lf 3326217) (lf 127557308317776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 14362001486) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 891797947497889800) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 8707601870102859120652) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729912970) (lf 12214362166) (lf 112161729912970) (lf 112161729912970)) (node (lf 99517816152213) (lf 6715389554328785485864) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 1130504671472320532) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 129752305074196) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 499763) (lf 7822230229749414133804) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130538758749208632) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 1153052357631524902) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 138549740404776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130537662861443182) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 135255903092846) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 7084306415907579953182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1053954476615417994) (lf 698136016963354636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 8707800028486463782924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86871016292486) (lf 14228676692) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 7527082322370501181480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 747687708499165220) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 114359276273686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515669) (lf 1135014320561684532) (lf 1515669) (lf 1515669)) (node (lf 1466523) (lf 9298059827641410191404) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 140754334285892) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953151) (lf 135252279214136) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6715398561535624495238) (lf 105564793733166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 900819986267308086) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 8559928836122088685576) (lf 15906709733) (lf 15906709733)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 7084333437505344225310) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 1130531059214909452) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438094895) (lf 91268994875406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 900812289685913640) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 1130537657895387172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162455) (lf 8560118002699601379364) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8191210140077751713934) (lf 138551552344142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 7896026214343152943150) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 16846028880) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 123157382692916) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848834) (lf 9298113881832055013440) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986864231) (lf 7674674271766769500168) (lf 7986864231) (lf 7986864231)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 112163608428616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 698136016694919176) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 6789041407241773760524) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 13087604776) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 8265060166213724373022) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 936833944174329870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919761) (lf 82473304375316) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 7084333445201925619756) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1130538757541249062) (lf 778333) (lf 778333)) (node (lf 206716105818168) (lf 108862791794726) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 125905692598437) (lf 139648580960286) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9298167915131978907694) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 2097275) (lf 843811) (lf 843811)) (node (lf 3195157) (lf 135253889826896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (node (lf 1044949476249747652) (lf 10402988040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792478797) (lf 91268860657676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080497675) (lf 12885450816) (lf 2080497675) (lf 2080497675)) (node (lf 101716973625493) (lf 7895981175048344272936) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1130533258775068692) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 17181081620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 819750800632234030) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 819749695416352812) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 936856485035114564) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 1153029269094957112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811120685952419553314) (lf 100067101294636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1008905279020580916) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 5239505895649074839560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 17181884534) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 8264898036627138740254) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 747682759690207244) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 127552744914956) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 14362894422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 7379517376979811090472) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 882795697320525860) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 129752439291926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 9298077842039919706156) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 16845946950) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 9076897063737167347768) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 9372080996614564446262) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 8264925058224903012382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1130534357749841932) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718443) (lf 7674674275065304383502) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672326) (lf 1130504672680280102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805995245751) (lf 108862657576996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033958558) (lf 1135030264486920288) (lf 15033958558) (lf 15033958558)) (node (lf 1564735) (lf 7527136368864564609070) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1071971070926241872) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 17181474884) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999397) (lf 109963377180726) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821735768159698950) (lf 918844280381472840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 107761266884616) (lf 7986798631) (lf 7986798631)) (lf 3227975)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 139651399532616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 738675560167014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 1152999579327774732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1134993975838097438) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1130531059349127182) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 101165002326036) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256777044238822162438) (lf 878307491996762156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 7895990184446622285868) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 12349300792) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 1153035864956862502) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 100066832859176) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 7527091336166825705524) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 129757942218856) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 139652339056726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 1062934733338279944) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590604) (lf 101164465455116) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3154370575) (lf 13423370312) (lf 3154370575) (lf 3154370575)) (node (lf 134702859460773) (lf 7379481348182792060968) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1130511268676403222) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 9076536757075279380502) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 918841538044854318) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 9371765739143089799212) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130531062973005892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 8560226100085774745656) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059377319) (lf 11543363628) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 9371954894725486215220) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9002641686692668473352) (lf 7047258181) (lf 7047258181)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 7449468943) (lf 6715389548831227346974) (lf 7449468943) (lf 7449468943)) (node (lf 59929625468997) (lf 1130511268005314572) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 17181016076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122889) (lf 16912769148) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 11007123492) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 17181098006) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269899) (lf 918844286085726280) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 9371954890327439704108) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130533262130511942) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002305) (lf 108864805060676) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 22542605918217) (lf 139649654702126) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 918839882334961728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 9002749773083725561864) (lf 16443547813) (lf 16443547813)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 810734799580200990) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 698139315632504846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 107761669537806) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243022085866012676) (lf 819747502097350696) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651826838) (lf 9298077839840896450600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1130512369261789222) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 134151425392676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8265006131814288850990) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 1130537660848177232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3449251) (lf 9076734941847163109446) (lf 3449251) (lf 3449251))) (node (node (lf 7046766601) (lf 117659958689846) (lf 7046766601) (lf 7046766601)) (node (lf 127008023044231) (lf 9298113886230101524552) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p34868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44de23e83e2a26b015c041447b88f611bc29f513389fe14fa898c25701a144be02280aaa25b0bb41798358a25721cc421859883ab05fc0ea51298bfe1094893c5d30c4544963fd86751062218a85cc17b00b217dc85c512384b619d2890c2e703a9447e1d7802f0791447635587370da9446e1178358a147428c3f5511982f617e40dd50638c02418a88bc6250ce5445612b80d6a2271fec88781b8a22301340aa510f90621f12886c52f08fd442e2d68684a2131fcc424509184b606e2289c3b9084e4242288c5110a5a144a814c07b2051441e264850ea20b1aac2ee85b6a203440408f4841876e2102881c045218543d616d90f4a20343b43fc50ff8bea13d41fa50fd909e1e3604182ff90621e3217ec2fd068a0bfa87dc03d21a543e62e88622a11305e484450f78daa0a5436c50f582f643d2854c17b03d206e48548082a1eb17b403181ba88030ee420050f382f603c416981bb21e3047c877c7c321db21843cf42cf80ea1012165c2cf067a0b2a805c07b201543ae09685790a1d2cce5998bb106ce2c9a599c36106ba0d7c59946df8a52148c1cb87548db31b7c2cf86d897df1afc3618beea1d317840d744df89be14fa873c0930151439635586d6a1c71aac2ee86d6a1c31a1434f50df87260bda86ec5b5004d436686c8f8e9c7f38fc86dce5b0e26395a86ccf950e263cf286bc6ab2191435604980cca1a7024c05647098e4e1c943b647058e0a169c38450d182fe075e30581d6a19f0e3480f50cd81a208a40498252a1970edc2a7855107cd1f6644683390fce1f62437c2df110e1f3e43787cea193180c3a68702a18f093412a822901554316381870105ea1432861c093015543060af80aaa17f132c35b50bd8126033a85dc1810452009a85cc2d5037542de00c85b6a16b17e41f9c3b107e542ce7d987131e9d42c61d8806707e942be1488358a15b1c3c7a350ab82fe181c2db50a981aa1e1a853c3410a7d429607480eb1b811ece3d990a390e61e22850c84d0f9321ac3e4509f8c2a06e484ec0d5109120463f988109107220c4428816a0b3005c82c509b883e104c6185099844e09b284bcd2b054232e284ac6bd1971424e26c887b103721bc40d509180860f9243bc5b70e521ac429f477d90ee1df441a858090db21ec38b877f8efe21b2847c5470e5d0f1e1d783c687df0ec41f747f390e21fca846c2d515ad06360bc818c8e631c7c39846ad8e521ab2845c3af0b7e10641e346ad8d5a14fa844c2a10b8200dc0c75087844e026406650858da21cf2841c4450a8a118a840c12d0af205ba059c57b073a1d5a057c0af001a02ca83fc555079a120283ec7270aee1bf43aa507b82b20e140638166a0f31b3436385b6a0ef1c843738744a0eb0d9c31e8734a0e720ec41e87e28ecb15d4393876510430e443ab44fb89f620843d4473f8ab21cfa838c7250e7a1cfc35585d70b6d41be0be80410bbe0ae410781aca0db01341f0402589a2009400b850f0a1a18242024775803a005c2bc80ce8ee700243ba8772a0d718bc227446b812e11ac056440980f21022834c5830e92419e7df883288130ee42848609081141962e983dea0c705fc172820b03a941862e0818ca0bf0e5c3a944e189ba138429f505d8afa05da82dc09904c6033282cc01d019d415e14c8358a0ab1554242505385220be2828cf3d1f1e1c447cb47d1a07e1f423acc7270eb11f4e43087d2a09f0edc0be804f004d4136264853ea097176423c83dea093176423c83e68f2f21cc3cb485b90e2216a823c36902ed41166528ca30a7d410e81f884aa083178402783e28fdf20c43f7503f90e61eca81ec16901a540ee3558706a07310a43ddc5ff206903d607a83588ef71dec3dd409f82be027a81bc09b019d100e1dc8402a06b0ee420250338c0a40c6306826ea0530ee48145023832a009a3d2d0230f4940be3348272a05b1264444c7810f551e163c287a48e5f1c7c397480d91122032815c72703ae181c3058758a053183420250278c160752812c17f03ad408e4428832a04304140858026a03f089c139501d8aaa13a280dc3b9081140668048582a02f0ee43068408a02b05fc30681d690132214404479990c21e6242ac86b10a9404e35586d4a023154c1b8900f8e4a1cfa806c8730fd5402e30681d4903b221440e47818f0220323c2c7851066160a804cfc91069208e41e882290431dfc4105007932e05c450a50058ab2121a801c36b1fd51d4e3938752a0031fac439884a9fff056c0af80ce9ffb1afc1b287329ff7089c1374ff9844e198c0cb824c9fef166c3814ff58c061c0a7f9c10f07b613c27f8cfbf10e93fbe180834d04ed3fb60c0818306b13fae11382508f7b1ef443887e89fd3112c29f4fe7867e09ba7f2c72506e619943a04fe380d2023c00680ce9fc301c40674fdf9f9e0e827eec19306de092a3e6c8790f993f6e1dd83bd0a7d3f6626084fa9faf029c0cf82529fab0a447e84fd386c228727e8c22706de0d627e7cfc90fbd2dae1bd837916d521062ee83e48fcb1ec406ac8710f79034e069801501a91e0e3c187e48ee31dc442085989113219c4444fcd899213aa7e5c19904393f2643c88769f8f01a40674fc58fba3f0e44287a49f83222c3d6c83d0f593efe44288829f7b0dbc1264fbb910622143ee4fb98ac2160a2c3c44908fd16162c385170b09) (ReplayFast.packedGroup 6 0x6aa8f5c5e1035947a61a38250a3cf010c218808ea3cb17840d5440580de10128f1c041034d478603787baa3bf01bc216808ea3bb1e643db4add86060bf41698adca13b17b484e44898bda07b40dc44838906149c244509f8bf2019c12d848b213d44c62fc806701aa44c40dc51db8cba1a7a8ecc26b0c0e40928ebc26b21093c067808ebaa2ff45fc86251d5872a0bea8e9c4d30d6603ea8e8c8330b01473e2c087771069473614882c4a397182c0e950bf853242fa8e4c22f0b6d471e07d8026a38b025411951c383c6211a8e0c4d500720f22845c459211546fe1cb8358a37b154c39c51bb8bb20f9a8dcc6052035451e0319146a36f153c27450a980be42a284ed09d222546d62a8847ea367041c07d50c5806a43128d8c5c9079146be0dd910f07e946b612c81b8a3570cec18051a98086469e2e983e2a34b17f43114f0189ea3c02735ce6b01c63be28d1cb8b022e2db28d0c20d00da023a8cfc5fd22b93b960bf860703aa009c14b80fa9dc33b9477781e71dc1204e40987eca33b1394420519b80de100a203c06f080d452e2fe914aa3331c1c3808395232f15ec0b7486181e221828cac44b013d3fbe1c98fee9d7f0b4c16a8ebea3231de43e2517fa002441284ed09d2209455e88285bf0072212c80683c8a27b17ac1f9511380be09642f681b8a20b16fc30a48158f8e205287fd10f2231431622d908aa13f427c85a50ad8bb20f8a854d1950bf2096484fc7fd0f8e06e2772c1fd03c63b92842c60703a5420e77b840d1de941de312879e880f17fc20350758c164312830c069206940ae02c90a89ffb17b484f4ff38b7645fa442c5f122252186033886090f305fc8154871876e4642435c3b7220921a6033913c90cf0ec487f484780ce455a422c70d215920f60bc906090771c7c83a48318e4a4212417c56920ed20b62519082905715547f9416782b2059a0c5c179031506460bc8190831305e40c4418f82f2063a1e2c3af07890f2e1d783ca82cb05640b2416382b2058a0dec17b037906d60bd81b487eb0ec41fa41b982f606e20dbc17b036d1d2e390874a8e8f1c843a347458e421d123f3c71f1ff91cce38f873287e30ec41f843f787620fda39ac71f0e691d2639087488f5f1f9c3d747958fce1e523eac83d0fa9201e41e883a8fb720f440347cb8fb61f2a3c7c7db0f1d111e41884468ef320c43bc47fb90621fea3d0c8310f41201643388048fff219c3ff479390ce1e4a3bbc8790eed0ce643c8338900721e440146a9910a1aa2400c8851001204e43588128edf21c43b746a990d21aa22ccc8470b3120a642285988a4320bc290482790561482400c8270a411f5641685208eef20a429044479002111a19cc7d5067100263bb80088edf1dbc00447798ef200228cac5f900ce12341f951938c0a10028acc06122b144660339118859f0ee416750e982fa43a285fc729217d42d603390b4a103056c840506b877641aa39fc7250e7d41ee2b7907aa11307dc844506d876e41b2410c7271041412e1db904aa0930edc8245065876e419282dc07320b503ee0ae80fa8d6f1ca435b4233830208ca3a8c7270ea11d5639387548eaf1c9c3ab41d382fe074a0e8c17f03a1113e1dd844e835f05f40d741ad82fa06b20d4c17d035106ae0be81aa839f05fc0e743e1876e0f821f3c3b707cd18ce39586328e7b1c9439e473b8e4a1cea39cc7250e71101e1dc8406853b060c14e41a782fa069a0b7c15b02dd1d06392874087c70edc1f143df876e0f7a813c077204d21ce3048872a0c701dc831507d872e41f2059c7270165405603d9014a0830edc8204fe58ab23f928c8c47507c5463e1a6834705f14636264850a84ab048c013424f849e0cfc12a518b884e40d23ebc52106721f5c416518980de40d284fc1e7213d461e03791858c0a40d289bc5d9226d3f561c98fd48faf20f43eb518382d203328c0c06d041244823e3c7db0f8d45fe0fe8614a28f07ac8a3517d889612128b6c60322d9427e0bd825b213d45ee84e8614a04f05fc17a9026a213442430a517982fe0b9c30581d0a24305fc890517789b220d440cc879103145d60178082a2e7182c173903a81ef03dc29f44df89c6137a8b8c17b04c206e21e4c3af079106ee0bd81baa28f05ec2f69146a2df0dc41ac511382f645641309112a2db1d3438041d780ee05fc17a81d6a23b175c88e500b82fe402a848c17b2121402e172900aa2d701d480d51338b7e179c30a51218c16448280bc07b202d1416282913290e70ee403c8509080d210e33a859910ba21cc42150f380c643ca8b4c55509d541a62b19068a2cf138c0aa516587160bea8b1c6250ce9214e439885290bf21ac42f50f1847a1714230914490cb007406b486185b613d487891188f3f19d43e387db10c91e2e3cf88610f154586205808ea2bf0dbc166515d8d561c023d1c7db0f45456e15284d7020145662f8849507e5455e16991188bef018c2fb90f2880b0ee42ff842d080913c60bf900a89db13b429284f087cb0edc1f251558a6a14bc2855153869a09b28a8c33f04d9453e2cf8700a29b1804106914b8866449a8a4c11f0fd21e6e438879aa28f0b4c0dd5137876e012489b51458c4a19028a1c6b306b14506078811ea27f16a42d58026a27b0ec416d90ff2232443e88787faa27705a485e47eb8fd621cc89cc7890105)) (q (ReplayFast.packedGroup 6 0x118469b492986a605741a4815f02b609b499388ef004e24ac4768d5d124d23be0ad892d125223bc6aec0c7191e11846274d4186820d4c128815d02be0edc44c8026999f333c0ed81f11845333e66781e5183d30fe61f81f303ce333a61fcce303b6342222bc15d02be31c422b802702fa339c11c834106a6094444c4c11884e109410d445786820d4c1288d4d1a1a31c4334815f02b60edc1dc8d411aba00d42fc806708ae339c11c85cd03b6063460887b088af16840d584571b36084c61f4c1181aa46b488a445783b234341dc8d5d00ce17e41db8d41006a30441a981570692103c2df93310fde1fec1e483c7218a0fcc1fa854908ae13042b387771016126c05a825904da228a998c0670bf2057c0ad87c5222644560dc9115194135360ae815f02fe009c2d08d4d18e24cac67381ab265f081461fc0e5187d4cae11c889c9a9b14ac29e83b7090e0ee487e823b0b8e24a46a68c5d18c200ec9958c6d0bd6103c996c1f323e347c441e532b8a5614f41db8487047624a46a68c5d08b21a3c6324d4d876e118422e8d37076e1a446a650fd8b420ee41db90fd047a227287ecc5d18c2314c2e281ab03b208141038c1318da00bc20e805b0bd643f2994cc7518e216ec1a0835304a205741a4815f18ae09bc12d93270476314c0be904f004e31741dc8c6100ce103c7fe532782ba057c48b8915004d4c9611d8c52a647057c0ad80df019e313a990cfff189d4c7e0e2821e9063155c1b88830a63b183403d924283530ae40d4531b837e0c8410f5319821a0c9c0aa53178c9219542db5315877a0ee428653138386183a3f0c7cf0fc14c46395862f0a7d4c3e0c0817f04d904ee25b83d1088104d609a813b004d4c3625b86590ab213241e692f509ce161c83c530b899213a2984c2c325c54c1e1168272a60b194c32385b6a6071b2436785b6a603158c93290670b014bfe2d3859b0db54bf622084390bfe406a97dc659090d4be60df90df043e0d34346826ea4cb0e0c93252f7818212ac0b387a50b091e563ca883ea5eb185c979c3f9086d4bc629a852f0a1d4bbe0b392ed8f4a16027bdc5630aca2a4a7b2cf651c0e10447bd52eb837e09c2974c62b089d4b9e87b82c4a5cb01d428a52e38bbe06ba13ac321038a085a138c275068e09c2970c65908fd4b7e0df82fca5bb1d8496cc67f25b14b3637e92cc973b0c3c1848b9ca5b706fc8c7d18f04dd4a3e187928ea5b30e6c3ab4bff8d7e1b0c5ff52d78c16074296ac5470fcd4b4e26880faa5a30db480752cf8a4a143a966c13305f51d261c485710e914b2e2bb8820a593176c0d547d98e421ba414787d90e8d40be05a902ea58f176c0d452c5837e09ba961c5430afd49962b192649077153441d52c18382009a232c44508c9206e40d84daa57f072486f52bd8cae192c2db529b8ad24a6a95dc37f0e8d4ae61b286c50e65220e26086e709b6220c3a3529d86e64a7295bc227073609ca95ac52f09094ace2ec83e4a5631f5443f52af838a0bda956c57124cd4aae29a8484a55306c416e47a98f9e1ea294ec55325394a9e2ee83e2a54b181c0e852a38cfe0e6c137807304e54a867df8748a53f133407d529d8ece4a1a94dc6e70e8d4a6612592978bb606b294ac19325261cdc126529383260b1a948c4c90a194a3e3618716a51b1f9c4f2528b80e6009a944c08504412ece35e86bf17654a1e32d900ea50b201c2bf48899112126a941c3890e8e4a067e08166a4ff1824200527d8cde1d2293dcfc90fcd49e63a4880d093549de1a6824ca4eb0d1c12652738a961af439952718ada499a937cff10e6549b638b877f110d49ae1c6827289fb0fac27e52698de21d1a933c38324cb1ba43a348239046222a931c60923111f6e3ed887ea4c3177c0d4525f889e14fa43ec87d100a119292ec04b034d496e08986e105f549660df826ca4af17540d4525580f2100a929c5d524a301040d54407885a101a927c5f9037145be36d86d5052245ba8ecc07323b121960b4807110ca0502926c5c10c29492e03a9184a4931a3c21c51b189ae46c28d7c4f305a246ba413c781104d475e03991d683130a840c452318bc248c2913c04b244d491e1ac92458d5e0a72921c5e1009e47b2920c1d31faa075291fc07705ca075291ec04b0bbe0b0c0d6523b80920f8291cc507203500ce2e08032a46f178402783e6a0d7025c83546318c6208ca91ac5ad0b3a1b6a919c5c10bce47c4019500b8406402a918c04f07c947768ee818ea45f108c438522d8b7e43f687e8614a45316fc91451098bce122c884522b8ba610bc438519d809a4672438c04910e148a61e483c70a9213042328805104d47be10391eea427174c90950918be64242913c2110baa489615b81aca43f0a8c90f522380f21eea910c5cd078d10a62ff8428a43f172c0c7521d821a0b2290dc4490c65486614882faa42f01c489851dda3ba04028c1c071230548562ff842521f110a621482cea42710941f152118c1a074a907c4130c29442688483f2a41b0f1c8008614a41701a40499130806700cc11c818ca41300e4150818ea40f018c16981baa40b177c0d6520385220e4c17d52018a46143a8ffc59b206947f61b78feaa3f704347e651f9824e03ea8fbc213008201b48f751f58bf6188a8f9c5d5035547c681f884b0c2947be30085d523db07540e981ad1faa) (q (ReplayFast.packedGroup 6 0x304e13990fd202a0c841104c0d8a7a14cc29585391ffe41123f8c5bf02af17b430a405598ba055c02a8029005e00b40758d8b02be4c24058824919bd015660f8d8b02be015407580ab267a02a4609823504921fc46068ef898271144675930880ab362c60f800b182602bc2288055201a33ac07593089827011c0058c1f046a015481f883d01be314a02ad13902be056c02d805900aa33f46098c92981b1dec41e415798ba362c29e85330a5614e406f80eb19b6055c8228d77267a124e0058ffe82af17ac60f8d8b02ae4c2486080af00520124023823519ae17048f841578bd6016c0508c1f02ae056c01791330b7e212c424900d0fe60f1c1f983f508a2124c24890c12452002c85e8c0c99b7307c6c58d611aa211dc99e9339015e00a40238d33046a336c899904310794c2623b847d1a6d456644592ac9a471144675c5bf078d320e641915919d5347e3458d8a9a0b1bf428a4c4b8846312a671d0190e69312e2399040983f362c0ec8c4b183e338c67981851ab201cc68f4ce383fe07c46714c1f989634140ec8c5d187633cc0f98c1e9a3f312c0ff80df193934260ff93089897312c0ec8c5d19e7011c68f4c4b9a0a312c0f8869319e533d667a8c3b184607ac6134cf59a12348c0f68cf49a1308040f48d089a3f176c12481aa9a0b4d040a98d1f1a0a01b40af818526764302682c1e31a094d06005803d03094cfe21b808ea67b11dc86051a384c212548d18a72928b05740af8944a677197405451dd9a02079c6b845cb8b960a9c8ee5339809211d4860533786a60d040af80ab015e011c126533588220fca999c03d011d4cc60ae815f02fe01ec013532f849a14f4295815f015e02a4024847ea6530adc27553258ae2059a908c5bb03da185289fc0691ffd332e08b86f119953f167e283a0a1fb01ec9084da7a242143a6cfc15b02ed35660f281ff1a11351619283ac9a1b0e7c0bb4cf984b22aaa669c2f703c60b4c55d4c7588e6094262ecc6918ba039461b4c5d830a01a462e4c6d8bf243ca62ecda718d12c7653a80c31535061662e8185011a2c72629cfff1905061662e8b1d01120612627cd3b1b0e103c6aa49458b42168c0134185830a313c34a8c6902be05746368027030a31746278b1d18ea1a2c34b8945040a4c9444e494586a60d24137894518a6228a63acc6902be057463680270772061462e8c4f187e2c741a983410692092c1028d0d18ea34cc67c868b04de35144a2825b19a6323a686c68b077235646848353069209bc6cf894504b63274669c495128131d61dc835306921a2c137894518a624f420780db192531b60c28c4f06a60d240bf868b04de2514629889e987f176402184311a192c7689f8b1d02fa05fc61f8894963b2c741a0835318ba31b4020824b18ea266411c8c6898eb010466f4b1d98ba31b40208b1d03fa07cc0a98cd298db2c7462e815d02be009c44b81fd02a6347a58ecb1d21fa313a58ed13f18da4ca47ff913f1b3e0d4c1a48273193a097c89f8d9f18da31741a98341128a48440e98c9d1ab231d424a80410496338c11c8b1ca6530d4c1a4826f128a036c64e513fa27e313a993c5eb220931960ae815f076e010c0134c4f98ca3ffc99380e3189d4c9e0748c64a22b0d4c1a4911498cb319406d8fff192d360e3498d82a64b08e46795323864e085a990c13302a9312e3498c4aa61307ec691513f8d2a061288ac26f128943f63458184985f012c9844c2b88164614615841d1a7530ae617840f1855437606f8c96a06340c420e841f1a6d40c661984191855369e06d8c9881af0d4c1a4815f02b6035c81882ce9b3716b4333403383e600ca6aec05b07e9353631490aa9a830edc1dc843c9a2305740af85b321b9343623983e299cf07d40414ca183d2020a63ac15d02be44fa638c77b0b31318616a8ac888af18043114185830a31c406d8fff194106160c2834106a6094462e852b008614f42438c69047a115c0218d3a98bb31746348fff01b6305a62ec0e52645315e0af815b182709ac06b485790ae1fbc1e3493f819e09ca495c56525dd23be30081d288af11844de418586820d4c128815d0692057c22b88ef02fa0614827892b004e0ee449f8ce7047a43f463a8c5d18c2315c994826f04b631b410986211826104449e4ce786a60d246388da7265e09bc686825b114524fe1a0835304a223bc0af815d02fa227401348ef88ae0d041a9825102ba0d240af893f11de09bc0bf802719ce2272477cce702be056c99388ef1b4e097c0668ca091df4c9c0af815b01ae05740af8c5302fe009c1db88ee99cf339c9928c70927f115c1a0835304a214f40ae83490a56057c24383b7004e05fc137894518a64c9c673893f18e1339e11c823d19cd314e629825f04b23442629c53d0a6614ac29c8c8704b641124a2c15f02b6035a49fcc57189e314c12c823b264d24ae0ae815f1a8124a60ed8ef888af115c1a0835304a2353429e815d0a56057c494823b047a314c0be904f004e121c1dc8c61127e24ac632896b091a4c8249fc23d02be057411d8c53209e14ac29e848718ae0d4c1a48fff04da313c4a282590c7a24fa4a2cc5706a60d041a4852b04da313c12c8691201e25126a0c1ab02fa1684013492986820d4c1288d4d08ae3504295853d090e3ffc494492d86fa0e82495c92b08ba116462e492b98ca) (ReplayFast.packedGroup 6 0x197488153e98e5608ac1ac53818ae24e029f3c875110241149a54255825209529f2c069011d1cc61b781930e614f8e308821ea7c30a5416253df8dc235da9eec28313b54f6e091929ea7b312a41f58498a7af12f43504731858a0b2c6b086b90e614f560c98218a7a70e140b353d182ba0a4c7e853b181964ec29a8c19f02120b2a3edc83b0fb64d42573cae7168d4f0e18993c2a79f12dc8ed53cd833e430a9e5c6b90e654f261e6930aa78f01dc0e953c58daa0b22951c67f044e4adc95190bd1fba26b29e1c30915bd4d4e3109352a7830f3424153bf8596479427653bd852219fc1cd8727044e3f4495b92a31ffd1cc631a8730a6a3153431e9350a777135c8ab53b986de0d34157824a90f3075c43c807319454ede8ec887900ee05ba9dac34d067e0d4c8e453b3869a0cfc16353b18192009a9d7c19b275b023411053ab8206009a9d4c2950d6d4e9e14a93a5858e0b2402581aaa747153451353a1844e0dbc7fd827323fa09340bf809300e64cdc0c9819f23da3f442d4939f8526009a9cec36f1fa23fb414a85b6a73715541e6933909cd4e665a3827d16fd2b9e1438ae6a72f026c0498480a6ab1bec9aa539584de4e2413953938892112c1195391809211028e4cfed23920d62590c28305122c829c7c04721cd4e3603a843ca71701cc890538980e607529c3c193043543565bf828115cd421e84390d51fb94e160a48ca2a7070a541ac5381817e059a9bfc59f0b361c1a9bed30905994dee42a87b4a6f30d647f6822b0b6d4d761b7935ca6ef01dc43c5375a6ea2e340608a76a6eb02fc0618a9ca6e701241f3537185160a0c562536f8d6216da9b6c32715cd4dae0348ca2a6d3110421b806f20354d9e03681cea6cb0f3423f5363813208ca9b0c0c10ade059a9afc3cd09d94d76126935b85560d629acc57b073a1d629abc6830b6d4d5637a85b6a6a706fc046821ea6a3028c232c4a508c94d3e115921aa69b0de47ef534b8f060e829a4c56b02cd4d1e1be8166a68b0e541ac5343832635841625341845618ca97dc62125f54cf608b856b02c94cee1b781931ac20b3299cc53508fd4cd608684eca6634a4c34e5309869a094a97dc08d25ef064c11052cd86de068495cc22704994a4e33c867d0b6d41a63909068a14f15648534dc7871a371a647c205191d48462f69210a517158497b4ca180b23282941c54309b544262099108a41f17ac907517f883245fa84ec41921393f662af8fd8a4d3016c99a5259872e4b3213ac08504e9494e2ac92faa49f15c4941523386de4a4a0c4c037031146b60f992328e47017c8d646a98e461aa2223c3b3088d44e62b89138a1bb0e0c86e4c9780de325a910c03b2441490e033924e8353177c0d452298a964ae28d8c0392361444e0f3911290cf01944335163892a17c412f9162a16742cc38687111e9932762ed8c9ca4130ee499851e5809e47928f8c21324a546a621991a8a1d3013c87450a78e4a11cc23390a7201d465e8209137049545ee0e28069043544e61c48746a22b06fc86f50dd8ad249a285bc5510972164a822c5711f863efc0b282d70e8d410e2b18580a0633ff42db8729052a3f427fec1c30cfa3fea7f3c2c50d263582738c763104131a66358c690a7d13ee27d81649b9f0d1c19d824c9b8f3f9c1d64dc58b02362e83387469b070e4c92c4d778af60e743aa4521888a15242904d7182560e5417b4d61869a0cf40c9824c9aa309bc1398093251534de1b79277058d34ce1b092729a3f0d1c19d8d018cba094267ec6650e7d337e1cd867f0ea5336e1408b7499af15bc3aa875106ee19a4444816699470e748cb4c9d808e09240d7447988da11e429f4c998bae3532244c0590911325e21593329927176c12381aa991f01b430592429917322c0ff81e51ce1322e6e381e71b9d321e6e381db1b89304e0ae815f1825320e0059034985745ec0dc4c1781c6305a02ac055185630da63fc329042d315e0a3850e910b019c4424c2b98ba362c01e8c2a98a700ec2e6818c9857057c0548c0d8cba02aa02ac0551b16317499e8c0c983f01cc85e478d81d64372249c01b216d01560058185008e01240148055183e362c1a98349185631fc3008c8718ae124c13981d30416324c02d8c8b18a6323c041878d0f0e1fcc6414c53801606140228c529917037c645478d81ae1e343dc4c9381be324a643c0550d0e362a63fcc7f1b160154343800b222a037c6434c7f9856362c02a8c1f18ae1a5434381b10016445406f8c93192e427c6514c5780160614024869518ae104420d8d5098af34cc20a8d36985701540059039181b01546c580eb1b05035e2e6920880ab01fc6c58c5d00aa102c89b8c0d082e10748188d3318ae002c61580d7191d315e99e8d8a982705f4023802680ab0154606cc5d02b6303400580df217a3272606cd8b01d64cf46b8405581d631746068c7f1826317402a80eb181a31fc1dc8c572662012466b4c5798ba01540758c0d18fe362c0ae815f19ae413c64c8ef91aee34042e08c5699af3ffc647c0df191d32662ec922e98ff362c984800b21813036075805518ba362c606800b00ea4cf486e4c0d81d63034609cd1f1ffe4372606cc130b7e3ffc06f8c87181a315e02c8ffc982701541dc8c5d2662011c62b807b00fe0d4c1a48fff1825315e03d8c5701be3262629c0df18fd)))) (q (q (ReplayFast.packedGroup 6 0x367c7e882b10cb60932547ce150e7e0e641cd8393028a2f2c5fa8b7f151d3c4e1a682b1049939ee3928d77016615ec301940a9c2b1cfc0a290d48e7f0dbc341873f0646064c70a4d6183260dbc6b0824d1a6e0b1411586c90d9e053410b82210c02124c8124e158ed2196c6fed27507592fa6392836f26ba093429582b90e811cfe192868306de1cfc56fc38d0ed20eb239fc1710d060dbc39f8391158b1d7c1d6474b86de1b3c330873a8e7f1cfc53b828114ad1cfe39f874a921f15c41c4829105f225ec486c6e102264fc23a5c68306de1da41d6838b16e20a0456f473f8d060e0439f8ac516264e042b887ad11162434487836f0ed2196c9ff83ad0e764b441a386c90d9e149c374874b0cd22fa2613c7690cb61a7239fc68305a20dbc3b4865b0e7e403c1d6873b0a4e0d1c36486cf049a09440be819f0156430c010828106162fa47fa8e7a97d31a8434e86330b6e185c25e4b7f8dd22fa49274683984e4f743418377071a0e6c1cc8a8f07262f2c5fa8be916fd34260fd81ff03ca3c325f4c0c117d133d6373924e984f4dd434183a30d060e2c6138347068a0dbca2281931fba0934162865d225e0054812814d0c020882613c683068a0dbc6138683071628044d68683074a33d41858f1299eb06cc4ed4c278326506c10b4b7fa64a1eb48ac46838d064dd254ec3890ae24fbc3a44683864a1a0a4bcce1503e63782341c68316fe25e40bf88dd1539305e0a68220953b089c1b78193049a18d402a903092f32dfc341817f12f207240e592cd11ba50bc394872b0b6d25e61b783ad12f21d8c5214a979a1230ec0fe8c2692f32dfc0b8836f075a26b4341817f044e25e400d807300da09cc34686912832342460b8c3292f30dbc0ea867d0c16180486780b5217a3fac34b865d12f22a7454b84a520a125e61c493250f5a222c9568a0091eb14e4299850c8d070c9434148f3881e37f2341c36f075a3f9c1b78b7f075a05c4113826d1ff623cc341801b003201a43b1868d283233d458946838d063ffc4bc4683844e0dbc39380cf1ffe42f4010824b03421a0a479c22704da3fec95788f311ea295c3469419227e33d2957c389255d421e6f681e71c2925ee14882f692f325ec4bc941896ff4f74a238b7f05024f74a23936d210d4dae035936aa88f0c94843543d887a12f2606cc0d04954fee0a38216a10f421c9bad3dd1421421e1b783ad288e51140c98171210e0a440e2923306de0a4416288dd02860424086810305f642ec88e824ca10f064c80a908704421804812807300ee064c1b79375132628049fd9233058a50f408686d50d5651329fdc00b002a0d3414a8d611fba173c05586510925421e80a93fb00da421c9ba89931402051ca26c5111476045c733544b985207f461e543d86de50f273dcb990dd24dd473d54498daa0b1aa23c36f075a51147f3c193042e08640c9836f029a3f9aa22c9db050226b2a21c5fd0eb15106374924ea87f05c40695289a51237b2a1ec1a10ba20b1aa1dc60b00e6074aa1cc5fd0e0550de2b5838921ba045c9f75435870e4a6aa19c2af06b150c601e824aa85f3f549e8815f00aa31740138635014e4cdaa16cc1318b94abe113826d1ff602d433492af264950ae1c6941ca8534e54a13c60104dd50960d08d36a84701b48e5542184e609b4303941f80da0752a0cd2cd0cf219f4a0c9292a83b1d8c1d6541b829a0b12a0cc729273940c6966864b2061503e110821927f701b486853dd873e0512957cfc10e9104e685d8139255d1a0e1cd8682a59b195c96653a1873219fc9db9394a5af04f417d5295a5ae40540e780770a214a266f081e11c2921e62bd839d10f12e5e1b0873292871bf43ac4645816a4baa0a2d3dd0516051419389ac828b0a2ca0783710e4a051432d864519fa1cec5cb94030d921b3c487890d25264fe49d0464585161914a0189ac8c8b196c14183711fca4fec0c99417282209341629295014e02940c0822b0206250c98180270c324a22321c6450b2a190aa0bc65b1ac15056324921aa8270434165530986de4c2416254118326093aa07c14514814756148831b23a91a0e3418681273950361c9815b025635c41ac826319454a5611383712529502e7ed9070a8130664162540783320b2a9dbc39b0d0609bc305935890f321e49db9358a80b06fc6b85371811a12f25cbc28326e22c845cb836f27fe500e1b881930cb6431c6b0940182120b129ffc6590e7d4ff632e824ca4fb15b493e4145828a0c9c9fdc28b13594fe61cc8176a7ef05040aa53f586fa4d829a5d34b11194fce09883fb0a214fc689c93ef9f82059292dd13924b605929f6d23127cf149429a8486828b05149eec28913894f0e086829327b54ef60a38ca302ed4e8e113839b0cfe337c9ca860b1ff51cc633f80b2828b1cc49ee828b028941161bf93e6828b0dbc8228291135a064c0df9115058a051410b502f8e9240bc992504586fe089c1b78361135a064c12686350cba192c32b805527461cd443a88810f0628041d088dd11b24114818839913254ad62308f30a547148c95a473194864f7414593bd0e620de450047318cfe0e6c7fd817f044e0dbc1b0873111021e0c1d093c30326093431a864b0cae015446e90308e631cc495153eb8cba430a398c67f07363fec95b8727044e056c9ac8fd10c164e543988fdd1ac2) (ReplayFast.packedGroup 6 0x3a40758dc2a96b3a1c06f8e0ca96739540728e0ca9631ca414d8358a95f0a74a56c01d001e02aa817cfc31f7e40ba090c35d29390476428879b000b0484002811ca95704ac2ac815b0af2132488386ff0a7e112483c54a98c421a72a53c19501120882a52c17d02fe086224dc445094a126aa51c195014e093aa50c0d102dd527e01e80aaa93b0dfca4dc30f074152663ee8fbf2535088e3748222a3230ec48c85497811a0552929c3b7077651449295495867e307a971c6210d494aa610c92e3043d088e1c18307051e05642b89139249e1f6444380b504461f3c954826ca9271aac3815491871a523e19483ac92870ca481846c1872e250a35dc38b063a0eb22ccc6bb0d821662a46c5ff0b6d522e00580d0a2b30e548ac54898d564bfc381519180ce46449215487872606fc18e94870f5a222c89c87490dc219a48c75487863a0e242b88d4502ca02d40899483a906360aa42c26f0642520e1a69114a9030a5c88a4631899a132c14e426784ce18c2a3fc0b51b054b8e02092e290df0e0c378886f21b951f63b18730a8f707241365479844e3faca3bc24d28eb011ca39c5d5035951c660f8feaa8df3f0c7df925b069a40baa36c5d5049d4f0625b93c0a0ff4c1c29a907ea8d70f642f1546986f20e82817c389205d4cf61c0933ca3d7166c36b47a9809e47aa16fc1170ad60b7c3d48164a8cf174436b5465871a0eb2a31c251049a51860239204a8bb3b84a2e945f83e607c46f9545d83de3b82a2dc047008a0b12a2cc75b0e614fbe9f787dca6af38f46f780d91ced1a063409356a6eb1ba49364977864e25da09cc13926e9515e85e807500d210eaa2ace831c9a036470254538592012c16354518042004c054540183325002a27c571071205929b6c3710da2155c3a05325829a51126a2c389264904e69b6838d02720dc43b48d44a89b0f6c087901ca88f1554243853509dd511672080410589510e2059220a81303047494ae787f210fa487c5d50ba20b2a0a2c37f0ada0e847dd9266827350244878139028a0c9c5735409864a243aa03c669016a09c2a02c5ad0b4a1c1a987c4c9260f0f3480e52c1834a0b2a940c6e92237030492750a5830205fc1374e61845a033a729c5770eb139463a483890ae24a0260fc273183e09ba722c0cf261d39061629399035538c603490bc9c3b070c1384dc18e56446a6dfc4c90aaa0f342734c17a85e01dc136490f921e4dd24bbc2912809243e4bb9407050e0da49b6838d075a1d8c9b6838d02e24db44d68a43132606fc4874b0787024d824bbc36926da0e341d68763280e36fc4bb868d0d220a1c6e08c1702e2387462e836926da0e341d689ad1c624e0c8648e41160e3912720c70f0e1a3902718c34d04ca0b240a6821e9c3b50240718e509b7f036ca238171214925dea0382871b820da49b6838d075a1d8c60b81711b7e25dca23836926da0e341d6876302e202d48524b078e2639824bbc369071a4c3c1398271260e0d34164810902060434583897725822c42583cb07038223740134b078d7a2c1a6dfc28726da0e344d69409016a037c13982711b7e08149d94dc186d24db41c683ad0ec6305c62e9407288e3704348868921ae3eac11d823d1c6231ec72982b101c60d641338e1c9b830da49b6838d075a1d8c0b89409016a036c6e05409a88e4296521924f132537060b8836926da0e341d68763280e0a1c4d69447182e4c3c1398271069a08bc0e18dc1058a05340868221283a1a648528e529b830a1c4d694470bbe081452188dd132616dc92786ab01be3702a03c1391389305e1b4903102720da49b6838d075a501ca0490e70152510c987802102be08b498393830d1a4a4c0cd8c1705954e0e3949382a813011402382caa80f0da49b68139288a2714a239409289a501aa04c34d045a02a40229408a80f02bc1b4838d075a501c11082170d26186430e868d02fe09cc90d90e7002601149f085b6a80f0e341b4817d0562177c0cc90e7015209cc010815f280e4a4aa26c369071a0eb401e814d21ce02a4116930704da1a443448205058a0a548648fab047639aaa23ca010dd2290aa22c36926da0e3409c94430016011402382c5069a05c49b6838d217a50bea178272a887439c0548015045a4c1ca17c26d0c0e0752826c555209918c604c8630a83b1aac7fb86d4a833208c27b541789a214faa0ac6ad0da9496e2b8838924b5501e3948358a4b73f0c7df925aa7330b142ef82c8a68b0a449a24b2196424e62a01c2c70bb64e929c9d39306b14fe605f924ea7e3156432c8740a7df3efc89c53dd8212501a9b6c139138a09f44ed5363811a188410f53518092439a96bc29125ad49e62aa847ea2b315e409e816ea27f182438150d58c161c0a818c39128393f9e9b183589c2b3fd42884dc98cee50526b0c52309d12fa629b852909d1256e0738dc892b3196c95c473f8bf6510a341c6eb098213ee2b584fa827325640c9868306de2fa433292b90d062fa439f8177028a256c4ac8665064e064c1b7941728220b141268d61014e040c1a3813897d31a0c4ac83272805256670a873f12b21a0c113865b27f22fa25fac56d24f12dfe9bd8190951f01a4036826c825f04bc95f49598e7e05144ac895b1c2a1a0c3928a8f27a2089c5bf935102ee367c9d8941904e52dfe70a8a8f0e7e089c341872506de)) (q (ReplayFast.packedGroup 6 0xc6c90e486d90da2e5a397c6bd0a9a1c7c260855f258620cc41a88191f921364399872f0662115440055c78cb21d6c39c55c586da1da49ff55c38dce3e5aae0c5ff0801486e2c2907329391936326921aab7f197c3668740ab7b0e2494d55bb86ba526a444c0c7111156e62af8580ab6f0e1c6e2535386424d4a84ec1e7213952061909480a7bb0c9c9ee53db820a4f6a93ec38724f956d61a980550c6a0d041284d51a14a3542441c56911051f661c187d895bb044c56e55b38a8e338a97cc39325f152c60ae94b0a84b1744a1252a18ac64a842c055b186fe0dec1bc8b72aacf0ee40bf9566ab5f5404a9b94159bee1064707455b8ab65052ad6c2c7233a0b12ad5d50d1cde096c74655a994064c0452255a786ce1ccaad2c5630aca296a8fcc10323f1568e46786bd11c556862b185650abe2a9aa7ec0bf29f94f4e05f93d2ab3f54e43114dbb81be036c0718dba9b6f03ac0748db6ab3b005400580a8ab3718342db5591ab2237340728e1aa6e711f49b95599a04e142aacbc2310c652c5e58b959501d637329bed37d07c1565658b8e82ab275404ab7cdf72ade383aaacd5591c1e079c6f3559181b6037c6de558f8a6a149c275558d86e21d02942d2851115362e6c58582a5434a844194b4984fa2d22ac5c56325752c8e1418289164556261a2833b058d561e0ed81f11bc956161c39068aae705f4ab953cd86de09349e68250ab0710ec1db83cf0b6d56061bf9068aaff4994501557d869a0a449ca557ba02a087aabcc4af0962285a93bc0ab033e49dca2d51ad883e46b28d9c4cd236555de20e8f62a68b056c9a255758cb64db2a25d44b03f607fc69248fd92020a0c47e5501aa023db42088f82aae706041265571aa0237dcab7c40f1bfd540620b841d1ebd2f862a2854317c1291ea80828b148d55b62ed8666a3f313448fc478b8f16046a58dc283163555a6ab489b92ad70a0c4d95569851209f44e755678c1a4c5aab2c23b1df1558e099897a9c9f08ec11c8e4eaac355840fd81fd1c1d55866f881ff1e8d31ae63580e51871557ea9a869eaabb1864812555b8ba21754163555983ca07fc79055578ba60f92aaad0090e65554e7628f4f05b63c2aaa8c5450a86288a9bec04f26f9553e37489fe9e2736e40748dee9be70dbc7894de386e24c0c3a04dc58ac63712684cd091be6079c0fe8de29be734246f481e31be555362ac847e9b37167c6cd554baa96379c0ed8ddaaa9707c40f28ee2aa7305f4a9c55498aca1e140b151b3852646ca2d8c5a30b62199aaa3c5db24a147e614991f8a5db15949768162aa8b010c1f155438da60b1aaa0c5470a8a28a2a9ec00d001603325ecc4af17b1336ea9e828b19b554fe2ec869eaa7b2afc1418ae2a6f30dbc9bc553b899e1bcc28754f38a8e150c51b52b5a56a3d02574cae929e54eae02293aaaa7305fc10b55379ef23e3c20b8e04aa6b17641ef53738bb24dcaa99c34506760b32a98c3970dea52faa97c565203154b61af8361138d54ae03795298082023aa93c56525da0592a92c0a31315548e02093e4a6b70acc9ad51bf8e4e0a448df552182d20552a8fd51f2a4207840fc8de6aa43376c0f68ee2aa3f3bec70781df1e4154762ee86d4a6fb0dbc024804d26f92986a838a60aa370d3419f82ccaa330dbc0d085d1049a34dc1a6814f0599545e096850caa2b17548d2551380e201cc4bd4a478512291aa88c27d16f92af6a7c8abcaa1f151c2a28be2a73f3fb49cf8358a7ab0c9c9ea4b1781be038c7024a6194c209f45374abd957a0a0413e8ab0957b2c5c1438abcaa1b097c12c8f24aa17169c2cd86d4a89305f40c19448aa1301c403481548e37184c38d532383264c8a527ca4f05060a2c5244a4f94de0a0452754498b6a168ca244fdf9a660d847ef550785120a0c52e55058aca0df4a81c5830f4a059aa80ca4f050e2982a7fcfc502cd53f61c2892a980f151c2a28543180d4bbe2b2837d25dd53ee16486ab278b4e649e254f985120a0c1458aaaa9ef157c27b4ae995d20d9c55854f58b6616a438354f395ca49cc5744c0b802e002c08842ef82b60bbc0b742e186b20b841364bbd8bbe1b5a5dccbb918162ef25dcc6bf1771416e82d912ca9e3176c0d754efa1d206bc2ed847e85df0d6407cc2ef01f1522e006948aa9db003400580cea6df3f6c9b7853ea9d70a741ac54e9863e0eb207cc0f929c9539e19381990112085aa72c6b30539538e14782df87020b7aa6cc56d01865362a40c125290121be08b886ea1df43bc0de5381870e4e02a70c579220d51be1c9946e97731af45dc52c7a4c24b1c39d54df86ba0d7c59854dd86c21cd2a6dc4cf0a7d21de304887697ab0e041c48bd4867308941b18338a9b319bc24d54d78b4e442a486c393037e0e242b89115121a0be267ec37319f91f86147837928d21f8416e53ef832a4fba722c01f00323912a6ac37306b1534e0df83211ae153460cb824ea99f065c10c54cd8bba45baa65cfe50cca1d3437c934f20f1532637587168c9f0e74393815b1fda193c807548f803a005c0684e7b86d6523a327c64f1cf5531e87184ea98171b0c60554c58d5e1b5aa61c5d7090d530637e9106a7df029c12546b58d6a134414e4bcb8dd24fba5d2cbcb175e0c245d24bcb861e0c1c5e554bf85320be2a5ec1bf07264abaa5dc1bf29730e4c7fd54b7a966) (q (ReplayFast.packedGroup 6 0x17841aa83430a5214dc918887109d60944917486590ca107c30a48658e5614ec1ab85310a52354c6bf88770e1a36020abc059174e07640ab841d082e219284fcd650e1a35a2432d0912c45055e4a887290e4a485c0ec8059174e21940ab884f05fe45d402c81d9174e219407288492122444c24482571a8e324462f809327c643d465f8071213e44c469a53e39a8e1cac39396131a95055eafe81d902ad330e3948725242d31ae03a80d090cb01640ec909118d621940758d7890cb31ac5d3961112a21ca4392860301ca589c43292110e1a11f46618c9d177a31e2661c7290e4a2ef46d5447d8bc21cac39282b9032636ac63c847d0ccd21965d381d912a217b402c81bb18d6584430193e30912095cb1390f505a221243f990b109e62e9c66188652bfd330e0758cc2ac4f03ac6c053e3ac22180c30287290e4a35a43868d65242f0ae45de4c6b83b201648488ba722265844244825701ca363c302860318d632546b48c6321ea024c8c18cc098d758440ec8ba700b242449f188491b1e180c0da91131b2a31ac64d90f50126485c66253e383b201648489611174e254410893e30c06363a9f1d21100b24244b0896270c0a4f8ab13d6110c1e312c6d453e3ac22183c348868b242236b24b2c965187948be15b90e8a153342c395835506961c9c1368c9f0d0a42a48d7c6051ab542e6395835506961c9c302924b04da1a125d3cba712a140ae19390e8974f08446c44b9d8bc20394637922f12cb03ac6b94951836a087c30c895092ab2e745e18307174d25460be85d5291a46bcb138965036a1cac39496110b6e254469a802f12aa328620d8d5312d31a646b5495583b21ca439393e319fe35a485c87c505fe32824a8c955005e1044b16902b06a20d2c17c87270c4225a43748950a057345c2fc902b1b6a096c3468db0ac5b1ca439393e38e0204cc381495583b21ca43938cfb0bf225546a587010e0613cc168960d2232443c6ae495599f617e40ec834b06a21b8485c82d505f21f143fd872712aa016c3738d4f07ea105434c8d38a35f4f8cb1381b502fa30f42ea86192c2230b41df948d1862309439587290b6e58b4624960d0bf2019c0ec87290e4e1c048d78702ac5b30941a583510dc20b5417c962d0c422542b16cc31081a30d4b15c6991899523639587290772523288fc72b0a760d5c29885291a9634d41dc88768fd71fac88f56298e263642b13d6271a3658449f186191a49589e0da821f036a30a4b138d1d082205f42ea861919ee1cac1aa8729069616dcb15826f1a52096cb14562b8d1a34c2b14c6211279589e395872902fa0ee49f18d250baa52329f1c1b527c5589642782ff22e9588e6ab8d3d1b1e1814b085175883a45d2b10cd89082e30e24b2c1b5043e18644b24b7386aa0d2c137872719fe358c16a825b16de1b9c5b9561d9ad633366a78411189925960be835106960bdc0da821f0baa50e439587292c2216dc10f85310a6e0ee428a835106960bdc3108965199a58746248d690822352ab0ec72712a60b5416d8cbc999b309467f841119f5254e4aa86e712a525962988537077214541a8834b05ee1c9c4a8896512d21bc46978d1705a63332b06cc391aae104469e54398e521c9ca1c41b5840a083c0da840b028e5834931961cac3f34f420c8d6eac3b0d441a582f70a621c9c29b961b8a1a1c12b06d60d041e580ab0ccd57081e34f2b0bc5df0da9427e39587272c2d06d61098205041e58640ec909f01aa349468581b5028e331a0dac72b0e4e018c90382d3212217940da96071b41586684f80d5041e07643958727028e58642f68cc500c6481c87a81b9212234a469782572c2558661028d06ac2f181434256158e22348284fc213040a07641078849213e3622b09c6030d095846395872902fa0edc2f085b6ac1b084c6c4560784ae1a1284fc72b0a760d5c298852902fa427c1dc87f10bc221dcb0147f1ac0e33dc3f88d1aac0f0ee4395853b0e520d5c298852902fa581c43b85b70c0a5834b07c7111a95583689987111b61582e6d491331a85581e2ed85df2c0e17b43898d14ac0f3fccb02c7131b55427e84f96052c12581c8828d1aac1317ac2f68cfeac0f3fcc8828d430d12353ab02c72b0e5205f41db85e10b6e180cb01cd212c031c446ca509f9aae363c2f591330c2a16ecb008cfb1a86427c6a786971a715806683909f1b1a30fc6b755ff9a0e444c64d55fd8b7e16f46a455fba46212d491b47e58bf2076c39187e518a557e60f38067185557de02f81e704b230aaafac4b9015e1a4472f4e2d847638b2af9c06d0082081404755f18bba3f32615c5ed185557361bf85472b9956ce2b295b2aa0b03042559504abdf0c24a3455ed805e17141e4546185725182916c02f040217ac91655e7abce3e323d9c7b3243d57ae1a7834905ed25261698948abd3384c7c684151f315796af28f8c9d730a841518eb8abcf384c2088f76abcb3ddc2068f98abc7395406d8e86a16317e4858485788c200d442b90f0abc308ec62947bd8f7a06f27a2cef91e8a577e1538e9ca6974d2c95d55dd8ac64a1495d55db8a6a149c27355d98a46139aaebc573252157562968592aba756749994d8b8ac6362aae8c55509cd37f61b58dfcab9f154488685929f9b153c7e655cd86c2410c6e28835107e3f243c195cb972e1c3c1d055c98522) (ReplayFast.packedGroup 6 0x33cc6284acf8f86331c6598acf0e521c9436a87c31966055c1a18351059206b402080471836039c6284acf82ae0d0c294872506a214dc2ed85df273232dc65c84ef08b22bec57f86c5159d23f60ff8c408f8723f46668c290f85124624888008f871f0c6c44d018fe6035439587290e4e240c57b85b70c16180c67d8d47216a19bc9214ccd9b2232ee2ef8cba95e71ca4393860b05ce1c0a47ec8fd0f860fa46c48d950bd6330c6c88d3d1b1216f46808af3199a32d468b8c3895e71ca429887270a6e2bcc83a8d069a2f16f40ab85290e4a14dc91e82b709ce36440ff8acd95ea2bc43628acc999b34f42de8ccc9a0334f46c485bd087a333683791811b22341c0a88cb515e7135c0f3915691fb1f0c1f48ccd15e6362447e843c99a704e45694af3999a1b843e183e90b7a055c29885371b12142c47e8c3919a6331427a81ff15e5334e69e87c31b12333447e8c390b7a055c0ff853107d21b8429b850b0bea1c9c8828af715e6212437880d522322b5c1728d06999b1f0cb0a8d8899832bdc25d8b1296170be40f4908c91fb41bc3868d9090cf012c91247c38f8617542de81570a5214dc47e8cbb09ce34f46c88867196a489c3878d2090cf17d402d872709ae46c43f487f310ce0fd46628cc10dce2c2a660c1e503f6341c8318d2091fb14dc2ea87c307d2055c39583550e520d0c298834b0e4e05f466085fd0e061c0483a85b7262a1a3c34c82e904de0eb468381e511f9330634c8db49977055c3948725247a2fa436a4b7383ca346256ec25b157d1f0eb1585d507d2055c39583550e5214c41a58537008210d43479523011e01acaf98277092617f456e45bd88161f0c65d8b73208216f46508699199932866508415082234e2650cc35081a30b22dec7c308162dcc82085bd197630c46508d3496e732ec3e185bd08162dcc9188cc1198f055c29d8529090233cc23f4b7396e632ec0ab804b021a51ca65eccc91aad2dce65d81570a5214dc65e9475198e48ac2758cbb0816055c2ea86230bf617f430087c30b7a14c41a583510a6e0ae417c850b199235a45b98d1c999330e420a8d6e998f32ec0ab8cbd19e61f0c2de853b0a5211fc660c6992c3932f60ab853b0a5232f48f284810d2a121a65ec3550686340265dccbb0f8616f4b108d5a99771f0c2de8c39082e355a5b7d09b186a105c6a947c38b7a055c02087c328e61ea45b796191ab52dbe0ab87c30f520104a3985bd16de586469f4b6f881e36223e1c34b1aca01a4298806b02de01b400d85bd0e560d54394835102fa1f0c64a8cff19822dbc6ad85d50b6e09b42fe8259060235a416d8b6d018229b25b7cd6500d616f4660806d19fe01a464a81570a620d2c1a88cbb02de0c0c0f582d305ee1f4e52680c115b51f0e6b2829f069601a4035806d02ae0d541a88b6f19760c0c17b8d0703d6331442382d30f861f4c136831505062aea65dc5bd081614a429b96191a4248c4837932896df35941a580690a6201ac03685bd02ae0d5429b826d21a6331c2fe85fb15bb14540a9834b06a20c04298816f15ba32ec6648cbd1902096424a81e315812b765b78c89191a2b746544b6f99a633dc68b8d1309ea0b5c12f8b6e99a7468c6948db115bb078c27a8adc998f0d2c1aa826d193e342c12c8153198e342c1a5835119a63492869cd6500361cac394817d0b6e17546c44d658816055ca944ba782f646425cecd3d1aae10346b745bd881616f45d3819d1aca34fc0ce8b9c9acb2e9c69e8d650e1a58546618d909acb14c41dc817d0a521cac29d83570bc234be43b8d94993b1c443868d1b19863522625c70d1b5d2e9e0da841d081616f661c81572a550b0e0f390f2836b36240cec17d0baa52320abc19d0586055c1038d5b040634740da85bd25ee1ca43928713177a35922dec19d058616f40728c63008e037c8738c94833b16f40ab8203040e05f438585df032e06745d380e501be31bc8738c9e974f039406f8ba718531c4c6904ba798f2439c653495198f244ec6534865ac5234823c7d0ab0d3d1c2e39587290772566a2dec2c302ae080c10381b50e561ca40be8c3d185230c41dc860d0b6e177c3898c44858706d41618c3885eb181c3958727091a1a141358c188587055c1038d8902ae0b0cb08860b2c02055c16196110c16080cb0a8d2e8587105c2f581570406076443282c31a3634ac17a819903264414017884b201a33ac22880e501be316c8698c8c85870b0c20b805b24590bd6394872517790b0e4328d49082e17ac02d81d905860bd46ae42c38ffa1fec3c7884f010603947f9802b18be350c65882c319390bd62798157082e16f465f960f0e521c9c30582f50e1516f627987290e4e219c2de8d4a90cb055c10188650e26346a432c1d9082e016cb1293268c1f1ca439385bd8c161c020abc1571a0d11f63948727227d055e0da8c3912a2330c5d3815701aa2124432841703b211f42f695fd0c2911f65d381570f8a03544248865082e1fec85884f301ca484429d85310a5214dc23e8d8d193a31a223ed61107d22e9c4a8821103b21c9c18c847d0e0a16f4386860f241e3eac3458d8090cb055c06a88490f8a0bfc5d385ed12a207643948725189643d490b85e1076e05f443285bd1b21312e62590f580b245d469e4c4b8e521c9490b90f51896355a87ad0f50816108c9088d5ea1eb))))) (q (q (q (ReplayFast.packedGroup 6 0x176c3488dac8ddb40a485c448982fa1224376870b0bb640a421588fc8ddb055c0f381ff184a1656215952a89131bb424481570b2a36a4679954718ee039462145958b7a44cc425900d1b1a16f40ab92c90b2a00a469146ed80a605f46a185db193a447a244c3b90b7a1cac29d83570a6214a40be84892c1644cc2ed870b10ee1fc46d88cc3189512266c783b90e5205f42448609257a3632244c84901aa12241dc815706aa1ca41a18531069614dc0be90fd0c1a13c403d870b257a068c80d82511aa204dc287448982ae0d541a1834b04de1bb434b82511a1e325c12d848918811bb62de81571a32096c2448abf085631322cac72b0e4a55b2029ccb70dda055c02985950d1a038c65591d716e6346462681e302a634c22cac0530dda1f0c1f481570b2a038c64f91d71a16079461e84372a45165602980e90dda1654071806103fe07f460c8c8d230241bc654870d194d165637687c307d2055c8eb8595008e220c0ff87f71849220e0f386ec8fef01a499f459583ce3162030cc9f03ce3222029c15700c2014c6d48cf301d231da029c06100a603ac621405380a6116431a80610f86331c34f85bd0e560d54394834302fa17548f883f1091a3294128843b8082430a030c7c3198e014c1f4806109161bb42de81570e561ca429487250a6e05f42ca8cf30bb6199c2fa87f7257a258c4b5843b08b607f462d886720de13bc6148c7909ae25b23fbc05302ae33cc2fa86ed0fee116c0fe81ff03ce316c60a8c5920de182c63c870d18f51fde24587c3198e0fa42de843717ed17d60748c6e8b2b1f0c663805300c21a7a1f7c3870a8e3712030c48b0be216f40ab872b0e521c9c0be85d50bea16dc249897112d6116422d80611106074c12b859507de13cc373860f1f55165622c8157002606b42de87290e4a1fd43fb900d10be19d42ca89031b5648f436a91c11851240e392896f0b7a46c435e8c29021a25b2441c3550696343c137825b128117d624586010baa16f439583550e520d2c0be861707e2116422d80611a1e09bc12d8b8480c3055c63e4053920634fc0298d430d26353a029c7c31a72220c6a3848b1106351c2f887c300c2240c69f85d51a72331c2de81570e561ca40be83f10bea11744318c5f0ff6024c85a83f319f6014c0328601271232fc09580ce910701840ab91d719f61bb40f281e3110517d64818d3f0baa1f0c66385bd02ae1cac394817d07e217d42f285fb0c02351c67d8625224517d639587290e4a16dc249896f0c6e353c3468d470be219d412b825b11de33ea1f8cbf712d63332030c9031a7e1f0c69c85bd19221234030890b0fed018603087290e4e0fcc1f885e50bea13cc3808d4a9217217c8b18d470d1a353a481c6ed02ae07f40ff81e71a3630b467d806d22422bfa441cd1b02a630b2376c7c3198e16f40ab88831a721bb4658923d121634fc2f595fd1206317c30a88490fe62b348818c90959b0184246913c92070284485815711061bb4658804b0f8616f44818235047a4b246a1490386aa0d0c6a78acd12062acc3448250959b0fa421b46ed8f86220c69c81570dda350c67980e918bd240e5678d388ddb03f43e18883198e16f40ab872b0e521c94393817d0c6a242c69f85eb0b7618544248afd12062bd4576863d15661a7c5668d012156352c3768cfa959b16f40ab85290e4a14dc2ef81a109de2b346a44aff993a352a376c7f301aa0ec40bd911921621bb43788771162a18dc5804afd87d21f0c21b890b91061f0c2de815702fa17544858d390e561ca448185b70bf62b3e6a3848b15dd242e69c872b0e52185c6a785b70d1a351c245890891071f0c66385bd02ae1cac394817d159e2bf42ea8d1715fa175444180fd0f8616f40ab817d12162fa439487250da9242e07e872b0e5214a429b84ef1afe32e426b890b19992bf65678883007203f43e18cc70b7a055c294853715fa177c2778aff0bd634949dd8d7e9a4b422c800932695ff35cc6d1845909ae2bea57ecacf0b8a220c01c87c30b7a1ca43928aff0bd618548ab884b09aa135c806908b15f92bfe56785c50c6a220c01c87c3198e0fa42de81570e560d5439483431ae611645768905078e10ec3f487ed008221540d58235228a368485582512152482c6854acf91061f0c2de87290e4a2b3c6ba85db15fe35cc2f5915709aa135c57ec6d51afd2b3e65d888301fa2fa43e183e90b7a055c5678611086e2bc426b8d90959f220c07e8be90f86331c2de8157159e349426b8af1121636340ab872b0e5205f467985db199a31ba567c15708b62bec26b8dab15fa1a1c6d1488382ae14a429b8acf247a139c4414d2582ae36ac6798c789a2f11645768905199b185c2db4cb98e4a2bc435e8af49107220c65bc7c31add2bfe3498d849107055c567888308b2116c57f8d8d18fb33cc3498c7c996703ac60a4aff88b611640ab923d15fe32cc62d8c790e2631ba659c157247a33cc69396051b392bfe0ab923d0f860fa42de872510ce0adc2ed8dab086e2b32441cacf0f86331c0ab888315f52bf66d7848b15f1220e0ab87c3198e1c9457f854b0e4e2c0448285bd15da0fa439587290a620d2c1a8853702fa10dc2ea92270b6e18042fe82f90a162b6435e8afd0706220a567c7c3198e055c6598c2917d22b3c57d81570e4a2bfc66190949853055c22c845b196e) (ReplayFast.packedGroup 6 0xedc8418ef89107004c00d91610fe121a677d823b1f3d219e0f78f3c90b708e472c484d909a3d8c2078f8e909b104c2068f6c8fef3e4c2068f708fe30edc1dc87f72a021fc434c95e68fef1fc442686990fed21361db83b92bcd209e2bb853e901725cc361894e8fef0ee41db956e8f930eec1de87c88fe30ee41db87f11bee37fc2068e048fe30ee41db87f1082a106c7af47f187720edc7b184111ef11f262c685890a7d1e7e033825b0f3e42423e1d37b22891e3e20e88f28e6f0c6cab1471d81823512385c4ab095e25aa338c5792a2d17d629a92788797135c1e545bd807a4e422cac057005a339a244d2490c4511562648d61252110ee70781f31bb50fc636895c885ff175c39b90e4856f13a495384ea82af07cc0ab420183de3cfa0dac5c103e6483a0abc1ef1e8d020e01d83c880c308ec0f7818c80b718244354053809e00ac904931c805701846b7815700a6479415b8157036a48f465a80530f520ae469096110bca16f48208431085e108c61c8d891aae00ac100805b01060bfc42786150b76363434b8d98836b055c02991e5036a178443385290a6e13ac91b82b788ea11cc1f841b580a6055c8f28355068606d491b847518e906d60ab80530f520d0c1a8921c80c301840299611036a182c3048489056d06d6030960308a9018603082b700a617840ab85290a6e41bc0da406180a648dc030815708764792261c1e703fa33da22ac2b700a611542198d8888ab0184029815723ca410421dc65d1b190ade0758c38833b039c6374061893e014cb08863501d60674030843b1862055c02991e50c6a0d541a182510b7a0edc2f0961101d606740308c3d0b760adc04985e507d2115461284c303ce57e43018257189221a48c18c1c88ab06740298635093e17841db872b0e521e3a15bcc3d093e1cac3948c192bee1e3c6124061833a055c02991e50c6a0d541a182512c2216f42ca84550c0e0adc0308c951ab633fc2dd95f680c311540ab805323ca18d41aa834304a20adcb088607033a17942de85f5091a327c03085bb0c2a212406a95fe8beb014cb0884550c06181c0ab91e50c6a0d541a18251056e051c1a5835504da0d4418085f501c6322464082db195117d65b6828115b5115631a819d08a90ade0ab80530f52013c1db83510a6e05f415b459582ae014c213952a856f01a404990bd209e09549d580fa833b055c02980eb2c22179402785bd0a620d2c3938351033a17ec2fe8601098610cc918808f2a4601ac883816f0602165415b848d091632922cacbf917fa2f3ca1b8a94898730c46218c250c4a122c12d912521691226298834b0e4e0d4429b814705ee586a21dc6050d3d0fc61aa834304a106d643384ea80a7014c07581b480a706d424f8cc700a616f439583550e520d0c0be84890baa067469a8c3123e2130c6af825108b216546b183f1087619c22cac68d1ad5130e029819d0d2635aa244c053091230c40da80531a6a356c2ca8d5f0082127c66385bd02ae130c63185f519fe42748618c948beb014c0da8d5b0b2a127c2fa869e8ce3123c64a45f580a6055c0da91d701c63252261c5bf10ae036c2618d6323ae32522cac0531a6a06d42de815719e6318c862900d1096036c64a84c323ae358c89981fd0f863472261ccff2c1217d2244c4890b2a130a2fac1e722fd165665d83b90e5614ec1ab85310a5205f46c68d910bb61c3469744c3891206d40ab8d9d19e617d2244c4891872362469e817d09861c2c2ef81b502ae16546d791d701c6329a2cac17d09861c2c2ef85370a52139c0da8459093e331c037859509ae053465a459582ae183457d901b0b2a07f4690459582ae14c429b900b1b4d130e0da8635093e16f434f8d0703ce17b430285bb0e561c9c30a884b201a422c00096071855122631a8669036a115624f869e856f11546b141b5856e35bc02981b51ab6014c4b4445f9a3a0d2c1a885fd0c0235a45858cfe836b06d415bc2b71ade363c3488d9888ab010433485bd02ae0d54298834b2be64f940478cff192a09dc0358261170a05bc0608a70856f35bc0ab87f10b2a34f46b787f10912115461c85bd0b76215c1dc863502ae0d4429b817d005e07fc899884b201a33ac22882b7008e518406f845f194e01d4049910312a2471a22fc5bd005e33ac22891b1196a440c64d42b78b7a055c1aa834304a206a463c91b118a20adc92e445588aa16f4308944b226621343e4884b201a35bc3f885e7091219a42dd81570a521c943938537078a57b48ab845f183648f4273863516122bc431e869d09760a341cf876c88ab1844a2584551871117e12b825b21fa309222ac5bd2266212442d884b201a0ebc6b787f10bce122431285bb00a6055c38e8727005e33ac22a845f01be1fdc48991170ce21dc4660825704b6158424c84c321fa303c41347f782ae16f46b784892266212c806802f19d61fc406f845f08aa21241d785e70c4a16ec02987f706aa0d2c57786690cde40a41378abe8fef1c9425d880b0ada12643fb8781162221de41c85829017216c38e89070cea2c143b8825704b6158c2c184c321fa20d460787768fef15b424c880b0f023f2441c92290b06334a3f8c0531aad1f0e8c0906f213d122602984891abe1a5c6b5448982ae06742448d9d19e631bc0728595187912261dc872b0e5205f424486050b6e)) (q (ReplayFast.packedGroup 6 0x24062b1874491e715f425e485d91e62174348890091e7018447488f30cd2238c2a3906906fe0e2445c890982e2224a405c5bf007607cc90647b78f6e202a483c9530dd21bac4ba48f180560932467c02b06aa0d0c12648c586da2b12458c8bf20d20e2444948978a86233a446c4171be921b61f58496908f089c3aec39b108d19ce18786bf0dc221b2277d07307410186030889711ae1d7441a883f1f921e0c478888d11c60d8469987e7172e57bc46788ab0d7222c408695c909de0dbc33988c4920333f492948f18a82151c45f88e30cb2494c3ad8373201d225e030889711622404471875b11e124061db83610a8e57bc3ef8fc91201225e2bb83b9077a225a480cd330fce2e5c46788ab0d724cd23aed5b90b0a150445f849f0eba151c47148f18aee4b6414188a2911b1d6c44648eb8946160a44bc1331a092236030839f0afa05dc6bb8913025a04aca7a487786d20c94818420183e60802244c78110ed074e93d883480c3006c0108061111a033c48081d311d6122414088f083a7008400d80cf0912074c4a082811211074e00d8021019e030400d848903a6225a244c763072219fc66f884704e2448419f903083a716a42d083b900360edc0e989172062054c18f89070912322a48bc36b050e0a0448b4901911a008400d80cf00c2240414089390cfe240495b8287123d22360b888b880c32234492806112ad2496310808d1a81244e00d80210af60e74a2c94a0911b1684009894306d60da40d7888d063a125431093ac92174fec17b488d92860dac1b480130b4206bc2d4801b120e19fc812832904321884030888c920f1d8c1c88e710ea615dca7a48fd8186126a479c4ab119113be1db83bd0aaa13ba45fc54511892236492827d1279220e01591ec90d30dcc32d873a90bf0dcc943485d8ab21d723e5c10d0f9521662ab884d8ed2196c96848478cfe09ca3fbc76910611fc67e7892c8f930dfc3e447d183560b2a3dac3690f691f2e1db83bd0da2155c27747c986ba5264a4e42df851e0c1c37582de83671ba418581b31e211f0e77481e51bbd1f062ab84e88f6f1af435f894c8f6b0a4418b82c88f3f0a4418b838b05ed1e660c982ca8ef70dfc6e2456d906a3f249144477895e160a1f6c3ed02ea22e21f6c49509760fb43b085750b26153c31f847687db0fb447444778b66168436a95a31f690fb61bf849507da188444b88c9062615b423b888d0f060e841b0835f11c64a7444e447786fe0ee41de92bb25361b8423b88d68ebb0eec1db92e08e47084c0d646739076227231fc5530aea1d742c943ed87da125603088be88ef15cc28543ed87720edc25d8436837307cc0ed8f2081af15cc28640ad871a4262030c7f107720edc44181d9015a0184426820d01ae3c54af28f63109a1a3434987f71ede122c31283148317154c080c5730b25035e056840d00c2035c7c883b7109a0ee447e40d7815a01843f88883076e2134106840d1e32085406b821311e60764af087b101aa211c0a38ece81af3ccc2068f3c80c3035c44187f100c2084c78180ad0316019c06b888300c204040ec83b71eee3eb4af087b101aa42443478fb08317035c3f8888300c2083479540d78d32018608080ad110607643f883b701ae062c7b68e891f3e17140dc86911f4217c4312849504be458c18a847710ba3c841e1903f041208147a380611df506e67d3818b81ae040405683b7081e39fc7b7818b076e02b420788830fe217ac06b8e7f02023dbc2dd81b91dea0fb43398f1504123ccc3da90890c7d19ce44181d90fe20edc39187bf207e063401b863f829a3a8a1f6c0ad081e0edc3f8888301ae39fc0808f6f037208ec77a41b98bd607641028f150e461f040c5c85f22c61e647b840d780361fc408080ad110607641db802101ae114425c80cf01a2095c1f6840f1ede16ec3cc869d1ee206e410482051e663bd411d914510b21dec3e5818b061e0a320dccf710c4a16ec2f5825703b23c5403381b90f7e1f040b8885310be18fc339872d0e861db23ccc6911eed0fb6010801b01a202b41f685f10bf23e841358f2087db0404010801b01ae034406783ed0d223e9a1f6c3b71eda3e7c2e2825707321144009840b0fe202b444181d91f4211dc1f687992be63c847fd81b90f7e214c87390f11cad1e667cf85c51df621a43e18c5288ef3e7c31281d9062a19d4790885d040a214c4349144862b17c43cf40d781ae102c1db83b9189e1f2425e420f9cba13d471441018d2a1a5c7d383b7015a103c7bb40d787720edcb0c8d88815b0ee41db8f5f0fe2220c06b8f17041a3e0c20c8f79040a3bdc2e6803b04123ce40ec801300420404019883d00c2392c11a80ac82030ee43f883b71ebe220c06b8f1704123ce41028ef7041a3e0c3db87990f6a215420c8f790b9a00ec7c686910d2e051c0a68f871f0a3b34752823b228a0a8407883c10201035e1dc87f101ae054c79c40d7841e220c3f8830307723bdc0d883b71ebe076410c80d705123e34629868d028e1ec47c38ecd01aa17cc90340d7828e05347668ea505a6035c15087d1062902b605684771f09083e1dc83b71ebe220c3f882131f0610647bc85ed041e3ce40ec85a90b66051c0a68ecd1d4a451c87987c109e6217c3888f8d1f161a4434b87011f0e3e143a1825b222d240e0f18f1891fb1a4caf248f38772) (q (ReplayFast.packedGroup 6 0x179c899880b10961144806903f0106314c0c782350cce175c3618c448417054c474420980b200ac1aa853b068614a43928727049a11fc1058d3919b234fc6a181790b8e08ec0f983c5169e2d445a58923156618dc22e8c5f0412086c6168af3005a352c41e85e90dc631c2104c20905750f16b0f8d3e857743ec67d95f71921082e294853b08fe0164015820b0576178c1e28d6f00262144015872b0e52116420c877112be1a7c67785b70c061c346784851802600ac1aa8343049a1cac3948ce51ae608ec22c8b4b124e103434f91af0b6d0f1600985290a7611fc01583550686093439587290bca16dc1e28ce51ae608ec22c8926878b05fc2f6961f1a0611644af42bb80b2082c294853b08fe00ac1aa8343049a0f1415d85e90bda587c4288459169608ec6788af319a121466c08af31a050f1602c8d88857714a429d847f00560d541a1824d2c3e171401587711df211645a5828700561c9430a920d109600e48068cad078a0aec26a86d88ee3171401d823b2659082e01587251aea33a46ce803b0b9a07cc20c820b0ee24414425900d207e020c0c784d5053e1b623b8c5e90bda3eac5798d0e8417004c6ce802b0e561ca42f18dab041617942f685b702fe343a105c02b19d2173401d91051096403481f80830d86063a02cc0131b3200ac39583550a761ca41a1852900b205fc300820b0b6e1a4c87c85d30d1a1a64126847f11de1dc469e8d8d0056338411d8ab3169607c422c8461186a43ec63347718a5214ec23f87711a72350c42890fb120e117462f4851994240a469a4771802614a429d847f0e521cac0bf85b70b722bcc4848d751afe36043538d7900563be40bc83af0c4a17bc3b888510f6243c4af08c6703e243ec61a4909881a106c4848c4120c2357a484c4591872241e01590fb137a08ec47cc23d18a923be02c820b1b320d54346834b04e623bc0368699162d01666cc80590d1a1a64483869322524784174c355069609bc0158343049a23e46c782e91ade106c61c42e99212250411d82e915ba343a484cab305d22502483c02b06aa0d0c1a582150d2609bc1268d8f121200ac77c8d03120e35d2484c02b01d630946108c41120f096c11d89150c3a523247ccd3911d303ac61642e983b607c461240599b321a346cc82e900b2063410a8355069609bc009872b0e521c9c34c86190c3a33242db896712c224ec3378d8e831b14dc298850b00560d541a1834b0d1a1a4c137824d1a0e063447488f904b62afc56083eb158523e60158ced047636a2474c02b11d10636015818d11d3076c670418d956a2acc1f58ab680b300ac1aa83430696337467f80590d1a1a4c1378d63049a357c12d823b03b62aaa02cc02b19ba076410a8c31005a01643498d5f0b8e08ec0c687b101aa42443468d6285d314c429b943911d20ba428648e98e521c9c471c5fd0e0123760608b6c91af2b241848aca9193166c38048c589563ee245fc4c909cd22e60098251049a024c81148b180260e4c11382911faa4f440af95b528b6009ca89947a91570e447294897869a0cfc1624857802650b23e5c7cb10ae393422c8e4890af11742308f628f973e4472c845b1edd0fb693e8fc120f50ef61ae921a80c30c6c901401387da018400981768777051c288406180c223e21dcc4a7243501861dc857d00c2056c42b88e92b9a238c39285571fb615e446b87c90f9622aa1dcc85702e622c41dc88e911ba0eec44b904310663efc44988d687730ee41de8670916305cc03048a3872a04ac44ec31b2431224e37392ba90bb419c2c244918ad21c8426085430afe20cc7df881d0e8e1d1427b83350921215e00988b890431b847ec406180c223723dbc5750ea11c2e1cb87568b530e2c2d440218722231200dc38d1ff5004e009817511ba01840b8889311d2228c9c087ad111649f446440138026217400d8021127a433a2d9c56308ed16be3af88208b530c5c90c45a1a512077c0fc8f2c82970eac110401382ea23740098547117e57144714013921205d446e89250026127c0ba88dd0aca160c4198fc302964e04451838d1f86351405a885d0b52006c8178271069a075418f925a892b3b840f781f303b63c321ddc5630abe25d21dbd0190fcd052e0a588a304fa22720a5c01302961a6400d8329071a21740109465067e05c449f414b8296023424a414b87720edc21e849481630e443a9401382ea237403083b7002651440a584830c6a0eec24085412b8a160441a88e31f9202c20a5c563123d02c639a83671139004e24a894d02961da4009870b0b4218840d58ef900260084058932b1ca9052e0098021016205d446e80610e16102c4a8894d0c4247c477c814b0b5e168433388b110ad052e2d485a1077216cc1db814b063e0c940a887030dae13b428887b7120e3e7242bc85d076e3d0471e8f431e62171c42b48b18b5e16843338f9103de22c24a8c3b9076e10e24a7ce0d03be3c7a385c1750e1623724a6c85d0b5e1684351869f0ed2199a4a1c3870cde030c5fa49418056338249ec171019d24e6015956491e30d544784911ab0e3be2482c1f103b607cc6f4485d90ba23e61f688dc91632414488863d11f12176334885d124a24e445f9581117224e4492885d0cd222c249cc85d0e15249603088e8923f15844b848b182e222c248bc23b1c65244e78281e71dd5) (ReplayFast.packedGroup 6 0x1ec1364971844e21247de8369071a041c157835910a214ac4b8853d08fe2a3c0d08045087e04341f24971871a089c4248fbd06d2041c157835902be49da478c8f112e207f40fd8ddc92e323c477781ff1bb123c60f7945e90930e34083822706d201149e888610d120eb2083c36906a21c94394802b058e212447885d70daa0da41a8802b058a0e341aa88490496516c1d6810712e121261b4835100560b14163872b06aa14ec3948529071a0eb44ba81cf015e09cc13685e510921774348847e952b09cc85288f892eb0da41a8802b058a0b1c01987290e4a053408686d52ab6175c9d7944b12e70aec4cc497180560d54478824b0d1221824b7c015001602aa0b2cfc502c925b614892be92d70814a0f4969821a3f324b3c29106360b22326c22f0c99201622284a50f2620143c080ed08c6126403f83bf07d210f24b2c5d120251e9638e87a5118925064a0875492c7157c49c4961814203b24afc6f90de616da4abc56527a51df62b185430efa48a23a8c5770ea12226444907a848f090c123835892a717f435985b692a3022c04380269023104c2598811227925368f2954709052506301900f0c52170249fc8490c521b1c33340838b9a00ec8518082927b01d4201493b8c5218142db49398a861602493c573231924963158097089d004e00993789247004c6f1492180264e7a48fc0132755242600994ca920f004ca55425580260952340c0130d0123e600993b091df004c9ce48e980264722439c01327692196009935490c3004c6a848518026304a425c0131a9921260098c98907b004c95e480b80264a4a3c5c013266104d600981348ee3004c810472380264c12372c01326191b8e00993168dbb004c981463780263b922f4c0132175179600990aa8b8f004c83c45c1802641c22dbc0130b6d009e009802684230844a8a44c3a06a1694227445f80ae03c43c5803a880f01bc8c542e980821c8a129c5470ac637142c0832d2aa9073e02290e6833b2b8c1448ab2831b010c1f04059a3960bec0e7403b805a44d2019c03b00b200cc0c687290a621c9c29b90752c050636814803b80b218440198d990056130c174821d080e00ec6838d21031a30e401583550a760d0c298852906a214dc20e8ce11b2234f42ee919d0d2e21c41628cb51b1a094c63482a1047e2ab20c6c02b0c22087461c802b06a20d0c35c82c70986105c6708d57005a067490f818d0f6221cc06a91471989101e02c803300560ba43928d9906860d44b01886508be101a23ecff12271117e8ce82c521c5101e0158c3919c2341c69e85ed0ee203ac6c686971add0be6182946885eb17b487942e9806601640a3834b06a20bdcb01820b8a621c9c29b847d2c3506d636c90e309d1067669082a31b2106361a8834b05f234846838d9503ba318202ccd8900b23664019818d0c3a1c94394819d28ce06342e985cf0d1a1a640da902905d106d6015835506860934b0685370a52139c0158d8d19c21c9411d8b2915662ffc0f78d2a831b004c395872903190676009872b0e520d0c1a8955b031b0674a4685b70c0217f434c8cbd0c32063422f8c30833b16acacf40599b1200cc298834b06a214dc0a3814d033a00f48d082f72872143c203802b196a33846ab8cc51a0e365402c8860833b00ac1a8803306860b146cc83550a7614a429b824b0d260aec0ce81b5235213a417a85d104162ca459783c11a79082e015820a85eb14dc29484e90e4a00ac1a88343058a1ca436e869905ea082e1058cd519de0a9465642f596522464a468b9c8417425c15182a7195d06d6294853b06aa0d0c015824b1b320aec4de819d8d321212073c601041a507a02cc1ef03b633da019c0331b320eac2c88708807730e420f8d6e8067054c01d820900b23664015820b0b8e00cc0738ef919ca33a46108cdd083e16ec0ff920f15661a7c424821b0fe62b342f48c8481cf00ac393896516de07cc2e08b511566086c073884b109240fc3f9883d000200b461a8c31221244f417a8c4281cf07cc0738d530bd64932073c1f3036a49343728af31ad100ce2e382090e561c942ec91370cce1a240198d73033a30f2019c01301ce00ac394872716de07cc4908b5115662d3498b821b0bca070c9268b19109619bc81f803318ed039e01580e68b8f00ac2e391370c6e039e77c8c2101ce315231bc2391966319a2e3c5c701d618da2f4c72b0e4e181c1e2c26b0d09082e01d80591b32082c1e285e90c6f00ac610823b188117a66cc80590076082c1e280eb0b8f24e46ba43c59ade082c1e2924b0d3d0f164b2802b04120f1461081f32052306401583550696086c1368cf918490f16015841f03fe2acc814821a857700ac15d88f919d10aee11d823918e5082e104802b0e561ca439285d9226e199c3449567043625941058c3501ca319a105c355069609bc15d81e704150aee0158c2519a2344c8d68c58841700ac10582bb1842039462a42bb847232ca105cab31556107c12d8c42841300ac1aa8343049644dc478403b80b236241048d9900561cac392820b1df234e401d85cd03e61a246bc85e70576587c899880b10961144806903f0cce020c0c785d709aa2ffc6bf42bb80563be40f98d39007608d441e903f1096587c899420b82a63664104820b083203ac15d868918850aee0158c2103e600ec2df872b0e4a)))) (q (q (ReplayFast.packedGroup 6 0xb141b7825f073e05849ac8ac50ed9097e44c817d1de61a2411d8faa846f168c2da86d7114e22ec7ab415191be19cc456836102a2234caf787dd0fbe3f0c7df8fc9267a437444788e504be1f6445388bb0b6208da3ecc32706de1f6444a41518292054243dc30911be0de41b095ef054e1f7c7e68fc92795054646f867302a223642a38881115a060c0be8327112a1f0c35c86bd11960434166836f0fb30a1444c47c386c21f642d8415191be16ac2d180190b6a15cc0a8854b0a9a21ec46588c10dae0434264827f95864a420a8c5730ce6237c2d585a30b6a2204193889502a21b54883828504fe1c0c44c889f0ec24e8a0a8c327112a05fc0c1817d12d2232c35e82850f8622640a8915e910319cc45688df06c2229c3f387d991021e0caf746738fb219ca43dc54b1196053c7e646738ce6234c099817f0306437c141889e8fe3151c1b0830f0fe21f9a3ecc32105162252339c8df02fe060c3ec888f1ae205cc09583950636236418088a70a8e19ca3ecc8df0fb20c6c45388bb10f6236418183610f9224b447287df0aea3f24399854d118223de3b090b690f7151c2d8881ba01256e23ecc4f3153a044c2b5837d11be0d843ec88a7061e05923ecc8df0b4616d40be87d911961b542a584c11a661af4165887b01fa206a3ecc18302fa0434162833b06de22640b0827b1c8a227a341c8ad11a6232c46f85ab0b4616d436a870706121bac35e8f568b63151c5cb43a98aca24e212fc15b04bd0e3e08b868286733514a038748863b1564ae342bb8a8e1602153c8cb1fbe237a13cce971db60a9c75d425f8e4e0e747f64237915a229c46c88d305be2b12008cab7002222d20d9c1171d8d0046008838d0722097c11b8325002216d41c8838b0b561c0c13c838d02fe0aec18e827d036623da18ec17f02fa23ec374830b1e22076c77942bbaa7208dc0be80110676060ca0d4279846e00441c5833b030605f448d827911fe0c8c162814d2a7109e61c5838d04f224da11bc011071e223c008838d072208dc12fc93304fa251a11bc0110ae205641c58377046e05d412f82bb27020a3c39087a70f5a0ce44459265125d0aee13e891a84bf09f448c423780220e3448a893507160e3449b83910b5616d40be87030dd20c1c12f818711f60ca411b425f87463bca11cc25f04b639ca11bc6e906c60c1c3ec82371de5007e25b9364802308e41d4831d0b4616d439286d70022007c01980a9057616c425b88a7117635fc0748c78863b0ea42d185b504721c9436b89751b661dac0be83a90b4616d411c87250dae25d4677817f1a2a076c47b89310e4e24cc0198919125e151c2b186210fce529443a831d1f7e499c48d43a984720d0c392818302fa0c94162810d289108e60c0818304720db44854239913224741d48239129205f411e89169293004400f80a8923b06040c1890b959e0d623e1cacd0f8523b677181e71df522ee35f88de874f1064906423980aa3fb411c88bb074e05c448e48bb82fe05f463f43a791ee09f447d81711c8908e611c8171123a225211cc239074e529211ccad706d20d6c0be88bb01d23be411c817502e223b245dc011003e02a410a817f030605f4046890b02ea051c0a6894911b212c445d494982fe05f477c8e351c7a389c4a48e2095af004400f80a906d20d6c0bf818302fa127c56b83a7028e0534485817502e22b747178e391c8638ac4a48e2495bb05fc0be88ed04723b9c7788ebd05a622b2476c931125e56cc4764ad78d2a0ca4a52494985422522567c0110032007c0548184959b07c40ed8dea95930dac008818102fa007c6069572958b05cc4474ac3a60e40d255fc4b50b252ade144889895673c0477b4a9d8b5605fc2da818305ee0bf41cb870092eb246435f893092e30cec17b491d850e0a2c140891d122a0e3472248b1860a538a428c64710a21d5c291852f201e0cfc319485186760d1c80785270c652126432905e8eb31be43a8434f8cfe1d62157c6d123f50a360df9052820f36ec6db8dcb01ca386200dc257073e08d400d95b5020e0e349e8822706d20d3ca2d8861075a0abc16482c503261a344288a8f12ea05f445890d7051a2a5c477903110922b843758b0e91df14cc29c850a9093435c0ad88490dd22932146ca9700aa311c6d28d671a5a105c2f58ff321420a32424c6690a6614e454e87490226222c28a87ad1092332c38e8ada90931c74581401b820e0e349e8822706d23fb49c1801b10923ef40d0804710162182424c38d06d20eb4157801b04920b2c11393830bae22ac344884902e242f2455c273109609b200dc107044e0da48fe824b12e222ac0cf85db071a47bc00d86290bf623ba455c38d06d2089c1258fdd033e041c7e88971115605d40478fed056247f42ed9383075a202c9e7869721b204e4555c4ab14a312bc51048ab820e0e341b48fed044e092c0cf93d11fba3f544b8942f11f247f42ed9383055e0eb4555884b271213c430588ab0d2e10fcab08a50915722ac9fb4a518d2e02d4528865d07c656ba528caf715ae51045284aab871a0da48fe83ad0d12006a4b8c369071a47f41d686891093433c039801a855f089c0838369071a0abc9dc95b506b10abe083838d27a2089c1b483ad008a2184346838d044e21247de8369020e0abc1ac885112ea01149e88861075a1a444b8497580ea) (ReplayFast.packedGroup 6 0x2d2eace8402957f224455f88c6965f15cc8834b298ee2009c1ed84e896331b447f24b158092210255fc4a9157d2c4620084030b36002c1f14b0f87c622fa580c761080249fc5804b0b8f06048255fc37d157d2c1630482ce957f030455f4b0384f6226a580c67b0f6d2bfe0638abe95fb1d9c2c94afb87aa4c2a579c13d0dfa53824aec37f076a0ec42b486e728324a6a0c7c173031d252e148831b24b1063e0c7889090471ae439a86352735063e25d818f12ba252c31f88229297063c579863f093e252c1be88c7157f0ec41d9856f157d2bce4ae88e6957f40b49b0495d831e1d9c4ae88c3031e33f457b8289113525764a585711a8a1eac3c088c707620ecc2528498925b0d84496494b8182231a44ec551157d208e0ba895c8fab1bf4288418f831e23821d7c2d31e2d063e57b8823119a063c1d7856f118d0ebe2a78af7075e0ec43ea854d11860f3469d8d3d1ebe23542b984c927920fec29f882588961dc23eac71f02b20ed41d987d510fe2e5c3f386b911aa25a44544823875e0ed440fc6bd0a96424c69944fb876a0ec408b84f9104a1ebc99e418f876a063c16cc6eb0702045c27d418f915e15ac0ac83b50762208c39086e709ee207c0c782d8904715ac0ac83b507620ecc41188e10e3e1ddc3ea87df103e21fc27c84f7022605d437087e715e625744a583971139208e470854d10452bde0ba88b69047239c0be88c2831f063c41195bc95e70d841be95ca95e315e49484aed86d242ba56ec609080d23b60cb861d044106e60dc88ec928745648cc49078d9616da3f9c8f902dd1ece113833d052e09347f58047004d1e2648389828f0f19bc28d894288c7064ca0742d987660ed43bb422587264b6a0c7c5190a2e1b9c27b4083888a059c3d387ab10061e4c3c0846301da104424c403bab1225ea017c5f90b9a00bc041803b0f121e1c806903f01aa1fcc9108c53031e44649218d5d24d215241b18225051e0b643d9447388e654d2337c387095619bc8344ad78cba400a567c5450b652b360ee8ebe95932b246f881df1dd92b260ee81e91bb52b160259472958705242884ab7807a430a3a7c5d70c5616da008c0110e9d1f3600887cc8fb300443ec4849802221224a8c01112a124ee008893a92bf00444af48b9802222e202dc01100b52a76008948c9247004449149758022560a4acc01126dd247e008891e8fc300443f048ad802222b212ac01104a91a06008868091f3004447c48658022219245ac011116920f6008883c90170044405478b80221e2a4a9c01118c904d600881348ee300443b8472380221c8a372c0110dc91b8e00886e28dbb004436e486b802221aa2e3c0110b8d170600885c08b6f00442db40278022009a4a4c445111d251e00f8535260d25060f88dec926f07946f04935990e07940f88e68926715cc80d493186e21b6a2d0c3490a661d5a0f6c5a125123bac0f68f04925f41cc46249258a9e12ec2c9491d8a8e231248dc547203248a248cd26f2b79096e1cd825a922f065c95c4915a3ca012c276488389e25662314c6a30c521a923b7c21f00820862178c06d0082177c44142eb85e20bac1ac405d81e201743b747d7852e4b4a3d9c4c10ace11143eb45958b2a07d43d9490b88460b3a484c5d10b9e1ce23f5c02f0fd5091612282412259241e4ca9229131d08061008ef891ff0c3c27748fb8aee23ea182c35d0609007e2aa801e848f00ac123438f87020e3a449c56311250f2e01c83ca8f1f10643c748fb8266530247bc02b191d239601591ee8203153c08048518eb621420c1c18312a5237e1b59464869f0e6c1a748bf8a9e22fa1f8c37107e123662ac95be91a7174487247f1868e1fc2465c02b23ed11c6238892485d3175417448c18ca24d3a45dc42b230d22d6392940a85c30e4c17048ad8e4a241a3f0c90919f90c1618287e0914f1c9ca06489faa6a4df244cc3452af922562e79518911f159c9ec48818b9e509243dc02b26b5193e1b9864e90e70c9ca0047f186aa21ca3ecc57712be1d523e6c5770e9f0db41c8874e8f870a6435b474f8ebe25042d745ab8a8a16ac4d246838b0a419cade4673a8de1f722dac75b27fd16ae2d195c513420df494589a68b47151c4d744ef89de160200cc297024a437a008c01115920062153c2391d2a0964797401980220a9cab98373003222d2153c011054e22d2154c72529a90a9e32d8018851b076c0f98f2c84ff0dcc4ac425f829e13a212dc5750ead08de345827083674b3c2c9418186320a320bfc6850d3505f62ba88f682cb15d496e4151860a008e1b0934d0e65006633988ad06f20c2401181b30dd2239400c82a68047054433988ad0612237c2d585a302fe06042da87030032232c36a86bd1e1e3d643a790c91eaa09bc12d889e8033054446f8673115a0d840be801902c22b14af788d90fbe151c7e485b10fce1ae4a0988a68033008c33988ad0612237c1b085a30b6a223c00c86d7114e22ec14787f111b23f3407e82a90f9a1f7caf74019911e008c0a88673115a237c0be810d05961ae43e188d9099215dc18488df06f20d842d5801910f6145c2a681651182044c13f41b382a219cc45683091e9d008e0a88673115a0c242d58019004616d446987070dd608dc0a081b3111d08de33988ad061205442d585b50e0e234c3758f5b046e05f40c18683021a)) (q (ReplayFast.packedGroup 6 0x196c4ff88431046560441986691f8630a413f82271fd6011c861827307322fda53ac05d15fe29d451f945902ed2bfe02e83730cb630a413f82271fd6011c861875d147d2a9e078811f001343b400449ff8a8a28922d0d47d0b41017651e805d13fe05d45dd4a7596062c7a4ffc05d02ea01746148a0f051629d40b28a3f13562644a5e8571117a27fa53ac17300b923465f982831729017651d8aff00ba29d460a88d095372cec5ae4a75938609f44ec405d94762bfc02e801b02e23054606405d95fe30ac0b88b1d0a8e0dac194903114ea2f3c3d6888b00ba276253aca9b14ea19bc5534c2b93560a044ec4aff95fe05da5e9c4bd0d3d2bfe6148aff1777283c586c28913852bfe507828b15fe28ec2a38a2f135628fc2b084ab123a0dfc83488330cd23efca5d8bff0e8d2bfe1cc867f1ff606c45a6836f067a15ec1a786e115fe2eec586830529a62f4a57fcb4d06de151c5178aff2012231258fcb1f05062d12614ca0f0506276223bc9571f8620cc2b2854508ed30962ee92e6984325bc85e4c1d87b613b260dc83d28e1306640388c4982718741d9931a8b431d8c2d048d184ae05c46098c0d06d20c948188991138623442f78a3e982b12ac5174c138aba5684607c76325b12e2e2b28b8a981b151c4c8952f15fd074e0e988c49807151c2c1900910752cee3748b3a97ff553c51f4b8b8ac22a6a58ecb8b16392ff651280a313851e162b2878512ad12d625a939a88430efc2104bf98e52415a5fbc99126c228ba041c0c1094a020a02eca3f24fa28ba008c01100b916660088598801300440044829802220a25fac01122551de600887788ee700443b94be987aa13b25e7cd45172a41ec6044a958732056c32e836f044e4b348fe9383119e029c40593d115292e2e05f80c117152e760748e1e96e710dc304936896df16447bb4823918a208a5a6c2270732056c393857b069e19fc9db83591ff61acc896870696334bdc9c3831910f12036a6c880d24f9210e25584af1805208e2c1856318111a9e25587868c73208c39945ef80220d9c1c485470b0641a441988351f863efc7e4871d2272569c39a86a70bde170c31c884296070a24a884aff8fce27b257bd1c506b11ece41e87b291b7151c46d495da4e6402449c490d901609ca473cb0b107d168633f85a107363fec95b8cdf0e4e0dac73d905b2745238641982ba91b720ec80488ea91ab0c2427748cd8d7245a2463c1a724c22452461c2910632243245ec36124ce3eecaf748b7844e0e4c7ea92af2706233c0e5883c915f0db4454c769064a519200dc3250035228608985a891371d6c42f44098c121022448c57706760d043ab93110fb121462ee83de8eb3186c35244fb8aae171c39c4409a036102403a8ca289f30db43af873c894f18ac80744978cee21421dcc37d1fbd0ed63ad875487670224a408085004d0ec62bc813502dd0e5e115822924bd0cde2eb86da8667328c5788075013623e406843318d721ed216bc67b0eb1063e1ce86fd25ad00460c788db0662151c4708543119a1514461801105ae235419b88b70666231c32c86e526da22f41dc88a8866f063c46d83310a8e2c0c4704331866e0cc445b4337831e236c008856306fe0cdc4489043254220cc334880905120a0c44d88a1044e0e6413988c7016a12ac1cb43318762056419843b1831e236c00885631699004616b88d5031e236c1da83b311ce15dc1d8889102b2159424b88b70022129c470875f1b2e473a253c8e705ae23542bb8497116e00440c788db076222442b28b188023063c46d85410a8e00444704497831e236c47383b111220b5c46a8577092e23843ad92d91142231c0c788db092e238416b88d5018e2bfc97784a3094e150c46188bd0dca233224bc565092d0ec646383b1031e12ac46d43b185ae23540c788db0b0a20cc40483b109130e7484043b1816a231c1cbc3b107660c762b0849885af0b5c45b831d066305c4448431d863a063c46d855f02b20cc44738af723a10cc60ac82d7116e0c740c788db0abe0ed41d883b30b02473c419871f103a2384a7b875f0dc20b5c45b8391063a063c46d855f0ea619a446384ab09110b5e0c788db0abe0b5c27d88af063a0cdc473839706fa0ed41d895270b020cc4089883306062074a7b86e116dd0cde390833685af22444ae831d031e236c1ce855f076a0ec41988581060620cc40e94f709f21b8408982d7115e2dbe90c830f11512576279895c863b063c46d854711c20c7445b8b038a8a5714461431d831e236c1d883b516062074a7b855f09f2044c370818f11b6151c4708543119a151446184f312ba1bac2da831d0eb622bc19e833b067e1b343638753060237242f24b03831e236c2a388e10a8213cc3ee8b6f11222c0c4ae4b6f831e236c2a188cd0a8a230c2a388e10666157c27d837d115e0fc4a4d88a896331c7c19b449782b20ecc1da871f0a8e1ddc41a82ba89130ec41d98489092d0cde1da83b302b2473a199c35d06be22a458c889a86630ed41d98581066e20cc19983311001206e2a3881b0fcd0cde1da83b309de0cd419b91ce96071d6ca2c864f160622825a8c67f29752d3e2198f82969b1c841da83b3239d2bde1da83b30e4215a4400418f831e2bda57fc38515fd1d263a4848f1a892afe22485b692bb239c4ae88d4831f063c45e8173157d) (q (ReplayFast.packedGroup 6 0x1b9442f8a210eb616cc51a43bd8b0a0ef441b8a350efe1d6c9ef928e92c3151c3f38c3510fd127633483e90939190e4f18a130c86282a446ca7f150a1e1c5354853932a260c4c68643a5aa402448e44d98a8e284a13ac543141900162be800502ed065e05f8b78800b047400284c90af2056c019857d04ea04b458290eb15e212248ac860924c61db481a9493002a002c0cb857d097a02ac083427582b6196c2ab837310be1d043ad812d0b86310a0cbc5552ba214fc23d846701b10016002811d895612c450c402598621e1c446400584ea161450388390f2600142e1812d06e6196c0b0802509b23f9497f9235023a33f434c885310d6522437b8c91016a2c141678ca92a02258208ec4510e5a08d42798ecf1f22065c32182d10239136626c8a1484eb00142e182748bbf37bc06f8e768b870dcc1cc8a7504fe30a45ec908084eb15f4002802506e6196c2e184bd1fca4bfc42994890dee324436d85df219a09d414589558506266a429d2ff025a43ac28884cf059e1b6c84085df24e9170e0028025025a0dcc32d85c322b22c1429284cf0e821b6c97f92350ba243822e1c1970b0a2d9c419883f1f7e1e0c1de8ba10f0e272a0cbcfe50ab25224978954d162a1212012c4890eb630ac58240058db215f40028bad140e3ed47ca81970ed9001609686d929e6058411a84f30afa2ecc25e84510cba00944aa81970eda16147d68fb51dbe20d441f85c31f921e0c5d182d1000a1e744298643228a34cc14195811725065e25e80250cba04b42448c75195a2c14a47948b09fe04440cb8ca9014a11d4013936b2bcd065e32e86990d2232a446080a508ea257c01385e32a12065c19549558db253cc0b084f30afa25541688cad0eda287c7d68fb51dbe56042e1811d228925567e9895516d60e843f18c35900e16125d9c12d0afa2ecc64f839921022c1406580c9186a14d426880270a223294658876c993f04b46578c67091231d46568b0529161b842928535193e11fc1f285d30d4a1d348ed4bb3825a53cc5d9839921022c1461a85350a221b8465895dd143d32c61138c67195a19fc9d086331942257a5d9c12d29e632bc6568bb2995f15f43b68f98995b1bf463a4caba462093a012c12d0cba15e41cc9081160a009465480a70fe532a69f6824e994f16748704c2b86e61494267873d1856403a582c12d0af243ac582850c990f0f942c34b7597b6321c3c38b74994b57a402195e49943187434f4c958fce28da5ecc047218513665ec8585106a206426c89e296cf2d9c602858489b3554450689cf140e282436195b70782136437084bf21d52d9e41f878316ce32544ef4ba3ab622e8c69995bb13e1327eaa88bb30962161441a8837107e3f243bf8783174634cc94789f0974728dc5d18b96976725547e98b6b07421f7c7e48a1d17662e5a64ec4af0f09326e1ea843c9933010c8564c9586f656ea648c48922b21c0a647c33b23d132360ae9416991344bc0aa4c8797ba0a0c5c34c39987202940134c85864e4bea640cf1905a63cf216dcecf0a223e5c16d90291e3131fe1be95ba98fb37bc0f28f0898f71a646844c798aca540a63bc0bf01822e2263ac51126b2492c6514c7385364b4a638ce0501ca3932637ce5f01ca384a635c1931f7931a670980df1d252fbe5c780c114f12e8e3f383610d7a57bc5d143b184a2093c11481a1033e16dc09a85e90762133c9724bad97de2ec435e8bac98cf0e74325865712be1f64632c68926b1318e33b863282a31afc0a84c618a4a480262fc6330b6d316e18c92188cc70a4418046518cc619442db4c399872009a62cc6850d39124e37f86f70925315607180db1ca9314614886ff00252aee9808aba989f4bc43194c4d8d7a136a442ce871f363e044428f1e989701d42884c49805650ca623c69704a122369328b688f1f3d943c7888d1eb931162f4809e980b12ac2578c048fe70e643f94c438e4a15e426494e115e21b1c29f86090e06171c8ac844d18d53106261853e81b3383474380d91ca930f698888c0987317a48ca4bd989622f6261ad02924963fea35bc4cf0d6d30c69328bc6985b04cc0304b6785062d9a5d0c37f2b7649945d042f986ba0be25e7c131179d2d861418b6095331a9c54c4c2b8cc21b6a614c65b1fd5301e14b82a891cf0fa428845b391ce16ca2d2c44f0b5a16943814bcd980e4c045e64c1b844e092a60ac34525a5303625584af17bd2fde09985a897e7089c2bb839b0cfe0d3c37986f918352f3e093802697771b0c5cad2650dd20c1c936494180ea009a35dc9411dd516be59d805d10460db432d88690d7628fc2d78feb28ca518413f4a3f871653a22d7cb5d147e0174411884d0a462cec4348391004216bc3aa867b063e40ea35dcb5d00ba208c59d836d0d7639ec1c8838d147f28fc4c889d917fe4fe25aec17110452cee02e876910452c7e40581cb04e12c760698106961b0e8c19192469607219466f4aff9c9a036c7414947837e0c84a5f48e590161a82411c05d10464a745dd48d183923fba411c8231475210e47282709047208c5dd4825a782007c4a3959d1049208e02e8823108629d40bb484390860dcc2da88d094eb3f9413f85df06e619647f58047044e056c54a8399240a0aa47fe86af101628be46085b6908727643538a2e9047283c5868a0f14ea0dfc3a1805d06e6) (ReplayFast.packedGroup 6 0x55447b1817705b61b84adb8bf107822f9216dc12d05b647545cb4013800a15f400983b102ee19742448a7f151605421d8c1350c82004c32e800512960dbc2be8177091221e405a8b05150a13fc3a681510b720684866936b0761190625584b117b50ec632e8451053e08d42c288390f260ec434c93231952547c050847515c6540407643b19f223be47c98e050c4a19040168b7e802715f4384857d000a05dc00983b0974353cc4e7866f14152016462880510710abe2ab82ae972f2f245e283c11785065e5cb819715192e5e06080c314dd2e4e21b8043087d2e262bb92d89087089c1b791fd049a4f3434e896f033e210a5bcc525267104fe09f813718712dae11585b696cf1b2c41e4b15887e10f434b9237049e01248634b0b872a31421ffc3ff0ed929fe0968c6125e2197425b93f3090a29fc58a43ff9fca1b3c32e8b0b07fe2c54a4580d107ca02948024b15a3f20dbc8408c39068e3f5a585c65d0b6e40d4460800b0d22321a579c22b1b912a2e25b836f03420f3c30d90cd26d61102542cc67025a31d463092f127e612dc2428a7f814a0342528c36f26850ec6002857d23f205dc24493592916430c33d83b092c305dc393801398ce367c0bb836f09120e7437986f929164f34863834d0342004a475d35918c24bc4288876d2b1a0fe49a086dc916b18242fe843e8763319c1ce857906de4d6433b83b0913f0f7c2ee889e901f46143dd869e8f0f25bc1284135800a15f409a874b0f0d1d464af875082a31d340a847e38992142c03c91068e971554264874b02ed1e1e2be8177000a04d4264836f02b615e43c38227259a0e649c1880b04e609bc9e687e1907a182c306850a8f0f04d406cc0052aea13242be810d025a43ac57886e521fa0ccc3b680d90f0e0a4418d8d708f0f18241b78703292616b414a82cd09da1a140cf921308461a8a06cd0eb0c1215f425e9579160a40d4931896f01b10cce26490eb025a2bc430491f906de122463386f3291601d486685e90666068463185b68e97056c2bc8c3d0992043409690eb203a45a402d8af08dcb4c6404692628c9f0dfc1bc8a8a8b670a0c5c443a98bfe144209ac57d02ee16cc1d4800506de197454a864f0dca150c46288331f7e0a2c141899b13be064ca0894a32b1649947de80a50dc227341a3813518b51b9651c86a713ad193e2da94f3118a20d47e4864f0b870a0c4ee45b38afa05dc1d49551118a20d47e488331f7e00141b7815b0b66089c1cc92cd2706202c1378273279a18d432d8c67107a537452281cb2afd16ce1d49551118a20d47e488331f7e00141b7864f0b8616cc32d828b0506266c4ef819324ca431c4e6948b22b1170e2448c670b86522c8619411051626ba327c283172e1af44eb43a98afa0ea40bb4643930a255c4e645c38af20e743ad875501661d2c33b895e875328b41d488351f9234cc51985c3076916ce14189d71a662772221c99712ae277a1d4c443075228b224ec55912450ea61d4898c888712742218004893b29442c24443952a0ed614189d482a323044af401f8ac211142518498800b001400f83b50886282c2b084ab130e030432181510a8a1b9450444438b661584255857902b600141da84c9003e190c39285570a7e110c3278a150dca28242a288eb10663efc4049265093a27d2327c01f076a193c32145b3803e282a1dac01f076a282c2b084ab141a261c2a180c102a31e944628c792a9228544198381022615dc404815113e90ed600f85b3141615842558a0d0c864b0c419883710121dfc1da8a150f0e170c4e743b58af2122405a83b513ea04f40a843b5873a1b0c18387170dc20ed22d9c01f13c512768ac813d016a29fc578401f800a007c25584af13d228842d987df093a3f2451692d50dca28ca2d9c2f9024256ec14589fb146a0dec4d38b5113a912762a187df0fc63f2440392d5208628cc51a83730b69007e2be801f02ed0ef625b8f9882a31bf4360849d0a21007e0ad8005077a16cc4b0801f02a20dcc2ab812d0cb6170c6218740894f129c45a41518992158433890eb07d21824370815122b202d43f0851b0a8e12645228b0b101d1f864628833106a3efc7e4958b0fce29120a8c6e1292636fcaa088c5106620fc7df87832b160be4502401f92c213242d983bd0ac215e40ad872709122bcc05a801f0aae14fc221867121d60fa43f08499101e1e043c1883905f223142a289f8803f122405a800512c22bcc26485b3077a15845428c670ce20fa424c84430a36111400f8a2902a227e2542c80f0f021e0c41c82f9123a280a4b0c5b3077a001454289610a86231441f878302420be450295bb05160dec4d8935313bd25862bc896114721e1c2e189d6950b15e41de85b312c2056c0028489073a51643ad948f291635dc615907d207a539428682a907f617a2535c6fd05f92586a7988c5106a20dc41f8fc90efe1e0c64a9229061e56ec09086c30e2e0dec52286e1069e27722d9c3bd0b6627c453583bd0b6627c44b089eb0c9f155c3ad864e94ff0fa418e4961877a16cc4f8837312c229ae4f987870b86272a4b0c561258620cc4048489016a16d43ad89e7016619a424d45b38ac20d8448e895d107e27ac3c184c92bde573487589e10dfa27ca1dec00513d2258451983bd145a16cc2a286e5144116ce4f4896114660ef451680050aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6410f92f7202a564423a80a5179e139c87285108297255c44692d5153e1a9c55440d9800a1d2c07a80ab0c86041c0528bcf02aa1dc4585862101b102ae07a8005074a1d2c1b5857d01561da447681d70c42052c10f802b032a071c0e2885705b6110c34b869117422fe48968c4f0b6d110e42b802b020e0914555905083af075c25e810683af04cc01988ed03ae071c81492910a2214cc37b8b6b2259075e476897b05fa087c10b8a8b05ee439434990410482060caed8632815703d4002874b01561d8c3b488ed0c42087c97b9015087e127c0eb92910a222bc42ae86e12a82160c4198fc31f7e110c42941d7a02a13240eb80770a16409429185a702861b5c27540ab8afa12f43a588ed000a190c1f1803301ea13241d2836b020e4304575896f01561a4c00e822918d60d64a7287bb248a57642854643801606540a5955d042d03d63cc864301ea2b260998089159103d6321879901ea00141d2874b0266197434c869111da528c10f88c116ea071c5cb464381ea127c00281710ec61da4a79864291e727743f389ca8f3303d4002874b0afa23cc9b88133074a0dac25e869911da2c543cc8c4707f22e861a6822b05f62e5e37b85b68f87133c3e148f381ea15f49b8800501ea1d2c1b588f30d3255ec58a48f391e603d2221d13908852dfe0eb850c96eb0bf417d8297038a30e2321c6430b092c667e4928c8c8720cc7e184432602190a575c96f043e1f5c2d390248faf0e941b594a702964bdc86080ab04820074a75461f87f601f207ac005074a1d2c1b587630ed2187c32e94a315d602945e787d701ea2b260428ac881eb001432e94a315d602945e788cf074a0dac0aa8b0b190a188408880f502952c2e08e95948faf1974a5180a5179e1f5c0468085029a30e452892d3069a0a6c12682e90d3e461470a47d7a94602945e781550fae302c0c992f7264634dc80a8af392ca1442575c107049e120c04692308c3f00143b183a50e960dac57980a102e2187c099879900fe00f4046949f218200cc114809717f255e42c287911066158c7df8a8d0a221b8437f912d0e8a20f40a8866918bd2a36814926305f91e6654686930492052a30fcaf3000a25bc3b483a50e960dac30f803d011a051c0a6949f218200cc384801d045205441ac90f72af22bac288879929c9187e579874b0c3e55e4aca461f8c4255ec30f4af3820e0234abc8afe95d7023493187bb20a12b8e292852318c2498c28647d7814e30e43848217005603d612080f48c3f10e421f80490c3e0f9a09bc1370fad2b260a687d718711f0e37b87c2951b0dac0998155008a44bc863801d03260442545c68d043d2a160da84ea94ff400c5ec824c94b712ac2588aef05022e123c8c2eb01da1e447e1844285d7296c05f82ea94b72a840618a7a8ca31ad48348ac68c8351dc12841fb98fa07ec32044638e52194446741f594b6118c0fa81e91dc5296e5648f0a83c33be40f081f703ba3c6a0f0cf3f03c23c224bacf3d03ba3c624b0d2230a1523ae113836b2532400a44fc0d310bf05c400247e1844e2a3c047804128611d2e1d5800481eb057407a4709a02a434428846b58f0a296c11cc387047119c635186290d0908e611c90688cdf19bc6e880e51c3d19be06f80db1b8519060f18de488c72b246f343bd84a2176c125439597f21942199c5370d6a0d62175c0c117210b6e09b85e905d5054630e94ce826b0d9450940d987f610fa012c6570b3a166c48b8c58802711140638cd6800b0094002857d0e9615f40bb80250992004c002836f02b615e406c8227259a0e649c1880b10861f847fd40d981b200962be81770026054467e94f30cba04d40028a9505b60ccc01284ab17da4c045e34025a9e628542b1928500490cce1b78291027a0e548ac831b0e6e544c02c819321990b6e0028151152a1974009813506de2bcc0598d7709120e743ec867b0de60684866936b00ea0b6c24f86410c3625d216dc39d15e61f641de81a101662a5432e8f990d1e2c641278fa719b611d4ab841518afa05dc09a8c0d2aa2004c002836f02b6054411392cd17120e649c1880b10863fec31a865b107a28540e58563141a160c41a8fc9179a1af48474151826a554400982db02a2217c29289cf142a56dc37090ea85b7004c002857d12c235da0a8cba11429004e002857d00260ccc96695750eda15dc1a78151044e0dbc5f982db0eb90cce00980050afa0ccc54a81768667004c1998227026a00141b7857d2aa21c243b6827f1852196c0c9896f266e4f347ea942f06ee0e647bd8c0d0b0620cc7e18fbf142a30c49b0898687ff1a5c97a883c876315e409687f28667004c113800506de15dc966834f17e61d740a882db98ce4f32009c005002655d42be876d000a004c2be833302ed004e2be80130eda196c384800505b615647f286c90d9e0ec40bb84b723f2056c53f8b0b2926182445a867112a214d40528484876304d43208585106e1dfc4198fbf0afa004c3b6800505b63f9436786c90d721c240bb8d9f07621b845859493004a17f45ee87150e2e184c181846315d50ec6096876d1fca1b242ac851125e20ffa16dc57d00261db432d8135000a554460682db0b0a20cc7e18fbf139e0ec450a8957004a56dc33781330dc223ac54643b1981a19a4ac28a1485b704d46068005113e2dd44e7857d097a) (ReplayFast.packedGroup 6 0x60c2bb83910eaa19ec33b814f02921bcc4af883d0d4a12f40d1850d00fa10f4268833307ae17a20d1c57d000a0dac04f8a3f0aee0e443aa86f30cf620f435284bd0816127c33b895f0b721c9c01292a502e2060c27f83fb034641aca56850529ca15041ac8241077a322c48280df1bae57dc6ee43bd92fa1e144cd41a3877a093c0d180fa804b0dac51f8329075a0d1c1c885df29ae00943c381d70c860eea3c3c60710961e1c812478f919e0dac9ae83ac8ef3084c123474787221f62321c8bb0c0a19c22efcff50c06442a14ec38b17f1091ea5a80eb01c637420e0cc55173a578a05dc0bb016e1de20d0d00f0e76155c97f40a78546577a04fc005013e089c1c6817103422b5c60f81a1000a027c56b80a5014e2f3c1b582270cba093446787690ec6070400d8171071a09ac348868d20b242f4547807503ae06b43d4859f03a2515c123831f1a12168cad2855d0b061e3c41a8b1915e9091e11390c9053a143c29c835883af0ca410f41c180360e34113836b219e02b4303846315ae197405380a5049a07040d6859f03ae052e0e4814b10ae0d620ebd42f09e2005c14e90c911de0d620e0c2271ff2070440594b118710686002809f071a089c1b5818303420c7c0998bf90c86075c41e825c83af027c0d08005063e089c1b5801b219e360c348868d0d12518c0eb41a1800a0dac04f81830036089c1c681710756068412e87690cae1a4c34b8c210496091ca6281d7955643620d0c0050756027c0c1801b071a089c1b590cf015a181c3b486910d1a1a240d09003119e09344b7896b285e23b43eb94c50d662aac2ef81d70e221c4c7ce4643839604fa1d2c5450f490976113836b14fd06861c6822706d60d6434488ce8307015462e8635266d052e14c81cb0f6502ae3618aa28143030c52a409f8306127c0d080ab000a0dac2be83a50c8605c406987630ed212dc3e0807f086210ac0a68147010e027c288845501421b848e585850f2220cc41a85631f863efc7e4814b227224043a3879f04ba0bea3e0c4b70d320eac1b58c7b11e243f494a8b15287a04cc3d4810d02a91e6687e929502661f523c6c727104d1d2e26487c08307227c0c142458b9e51b2114c3f90bfa14420e8c5232219060e0d080ab000a0dac1d583a50ec6190c0c18aab0cba07440a3808b010e053461c84d123f203ec12681ad05d2166c2ce868523b5074632e88cf020e02940538bcf02aa0744346861b0c2e23042db84cf0452144428686b30dee14cc1ac9295048207d2114d0fd07f6247ca3a81f483a3342487e843e830700140b886430ed21d8c1d283ab034202ac0e8808b010e05340c18c39261e47e42c288330f3220d20c1c005015606841d583a50c8607440a3814d06d6027c0c18693049208020c1d49f012e08a40d0808b218200143b180ab06d6233c8638359048a1d2c28886b30f1a1a3430d863303051e3634f84371fea1cdc3d4474b81160fe4216869f0d0a16740d68df321b1027e043808b18ba1d2c07d824b04a200ac94b824727060ac449083ff013e563c91b40fb869a03ec2f441d183a21e34619479592063cf20e8c36b020e177c0fd81fd03ae186c30b8693278e07444678ba115da51da321c0ab0c8612ac4d34643800a1da4055876302e2190a3a5c087011614d42688c4512a116ae2a285ab14a51b062bb86c08927133c23c41a1800a50fc0d041ef8b3e3fda0d0c0ab03421d2c2be84bd0cba0b6c34c80050ed21d8c24f817106d60eac1d28147029a1e5428886e109264ccc23a806d08aa53cc2c281ef106620d43cf87999f863f240a544938afa1a4434c84bd0cba311c127834d2be60bdc0f78547132a29144ee950d249d07be14081ef0f32124c30980c11d111e66536930114f5110e2d184428e97001405581a1028e0e941d5874b06d6223408e8798911b1a4c8f085110bfa188c2cf85d50e060934127803d069a468417b47998e96001405581a102e20eac3cc8147074a00cc100952b008257cc28891dd111a476c30186850b5a16743818c510359223605581a1000a05c43a583ab0f320804020808f002a527c57f485384a21a7c11596128f331da43cac55d0c851d2e3b1800483df2e145c387a514e1068601980ab000a0dac2be83ab074a07bc24f84bd0cba1d8c3b486990d2223040b8864318f623c454b81a1014e02945e7824489272e449808b6c85f729cc536927114f5052ea79814b11e5091687e9295048a14420d0c251069a4a5409982fb00b20554249923d0342178460593e72ba1190e2d184430f0a25f20f7c005075602ac321811d03de177a321d5950abb12ac2588aee88872b0456387a5149107be0fd81fd03ae180431185d503de3be216dcc972a56093a0ebce0701be3a12055c005287e02aa0cac5850f2a03b209fc6ff05f903d62678702815704fc05580f509921d2c00287690cba528c0428147029a2b2461c870922d229449698151298904fe05580f50e9604fc0468147099202240a681950a460ada0caca8d252104fe05580f5000a1d2c3b184c9011a02240428147029a1c240a883e309d213b422a8c610c12524a01fc043007e13a206cc06b00de4a42055c0f5000a0e943a5836b0156036432e88ed294604fc5ba86f70dfe2e842db8251118202943468155263e1dc206cc0f501561554264874b000a1da4476864301b2)) (q (ReplayFast.packedGroup 6 0x4fc215dc28305762bd42d789292aea27544ef89d7092312ac24842bb85062c2c2d7855f06de27741b0895d057620d441f8fc90f0616c4af786b913ae57244e64b0b873e55a2581c54713e12bc63738dc48dcb13240968af10dca43aa57dca45123a28d257ac28913652bbe3b1867f1b8d2bb637d86f50dc62afa575c55516512b5e335866d17e92b4e2eb869c95933f0c9a44abf890641541ec8abe958f0cf48d54abb801e002c0a04aa9a82a3812550c04d07c52a5e0a794c704bd016602c82f692e30d1c1a6832105ed22ae38294930c122bc2436c5570d8e190a424ca7120691e1e19e8970852f0a5c082929e89f71d6c24b8d770166180c27d451d8eb6125c424851c8dbf120c24283db0896009a322c30f0c89197e32f849c8603454c1804673868a0d3414a88aa8ca7125c66f92d90a4617022e3c673074116ae01387710f0d147624b875b09f6171c329886d0e450b5e3ad82d70b550eee24b875b0a3a1b7c37d83ba8207040c084802692330c3ca7f486d90ca42fa322c31315a50d9635f83651231159e2608c4c8943130495892728933111425083eb0ace126433486448acf159c22284a110d929fe2a784ea916f0dbc45b493d89764b8a0c3c1871c65213649e84008f1f54d483286a48a571c8c80742e1844e0e341b587250ed2213432d873b10d25194295825d0f1e52b4a3182e1161929ee5e581208cc30dcc3308916927b24f45384a73844e0e4c6034a718c0a40a413842438486225a536c54729b914763ad84970a3a21262cd884887771bd443287230775212633d884894b712ac6004a55845a009a4b5c36d181e148c4b54a53863225ea4b5c4970eb62c0c329900e928f4cf459a493f83e23c0a494c75b10d2125c6bb80b30c061b7248fc22d111924161a6833f0591240e4f089cb29762672248c6e70921240686e943514d9128e25189d491eb43744c248f3a86a273a478c55f0ac23022477c6e72b6d177e2ef95ee91db12f435148eb895e300a46fc32328c9237633e8e1c913f06fc10e488d872642ba442c0a3136d1e6633e8798829700ac0a5487d86c2265242fc75b171115de2bb8c0e90974dd493247458ac64a143a248278ac21f5e1b3895c8887151422147d5814625fa3e0c5610ac62a82087c6d3021e4b023d9c4bd1ca91e7e5bf850a8f33185c3514791814626ca3c3c55715f51de601c915a87570eac47842a7854e4a523aac65719410af615e8c488b2b0e4c4a342f1884e2d3a016c02d0b29081610282f08c9f0df4327473b86e630a22d7c0050b5d17261138d8283030e4c0c043cb8b920f2a1d3c5bf074d1ad62eb893e8b9700dc2e54651aaea279a321c3730cb61d0231ec37b06fe0df453d45df9f7649922d5c75b092e0dc428e86dd0a4a1cec329872312be4ea228ec3710dba1cf2231c54513a5110e601883b0c7a147443e43bd8dd2362a1ddc3710d9e1cea1d1c3d500a10bee5a48b8285eb1134acb4135aa5a04d4599414b844e052a0ebc08d0c42075a0fdcc7b03f50b968598fa285b715944ae42a7a1fa45e41728510815b010c1f3409f9d5a07ac74d4025a082465c1264005800a027c01282a7015a2b5c17d8171217a01d417a40ad854e001404f80250306217c16d80ac83cb07fc0f28f2c815b2e2446f838d044e0dac86780ad0cfa48fc51f84f10a22082c8a190d486ef07fc0f88f0485eb237c0a4836b147e006c1c682270a22082c82c82f485f7237c1c6822706d6433c0568607247e118c00d8a3f285e13c4288801705eb539447a835885b753b4610801b11d50a9e0128005013e0daca4842418cee16da0e0c36b02a640c2012c00502e2034c01281c1000a027c120836b0116021c0a98147029a30e460a83ac838309040e08025013e0014153865d05b60dac51f8cfd02a6051c0a683ad206237f42888345068e177c128869d08ea0ba422a94fa854f027c0e08a5b1f31090642f80d3013e31a211cc1eb05e90706002836b013e00940b8832901a60eb41a2834727de31a40a3814d010a0702115c147029a07069698c38804b2aac04f8025000a4b2c0b883a301a60dac51f81c1252a08ac11c865b184e10d43504239aa8208e4749422b800a0dac04f8a3f004a4b2c0b883a303824a54069822b0cde25bc120884d10d2309c29285232072185ca49850a8483550411c8241054e110a11cc2eb0ac608e42c188331f7e499446e82fa848337440f28e728383034c2be84bd04821a849b3865b03820dda1d1c0d306520eecabc83a28777023431094a90cde092411043a383b215f425e82410d4608348f091a92bca22121bbd5410d6a2aec56341c18d42070478f824912510cce871930a848315f4abc84bd045503d607a85108457091ca59948b2185009644f8024834718742db4025813e00141b58a3f004a17ec34381a30bbe1a14347822b04a209340238779048e477c1dd41a3804a00141b5809f02e20e441d68153029e052419483250f321a3c33b81070e8e25bca3a85d30c361eec22a95792aa224441de4025800a0dac04f8a3f004a054c1d681470722177c3218510804b00141b5809f147e009495281710cd2068c1d68d0920620ddc2d58247093e19420d1c005013e0dac51f81830346177c1d194d7064a0dac51f81490a221814342883d04564fa4a57825083470014192857d013e0dac51f8025254a) (q (ReplayFast.packedGroup 6 0x24440fc84f502de3e3c7bc921503a106e625b8699109a239421d41578372051c0a694450562055c7cb8ecf1df213d44ba90171ef1055e25b8699109a055a0dcc1fb0d325582014c1710752219c0a9802901ff303425784ab05122d4a014c1b9053e47e41d880290732420406580c9020604b4279816101fd24461b887250732056c15682b906b2098c48840ff9d4e3b3c702805701e2046c3ce879701fd219e1d481b90732420406580c9020647e41d8812d02e205544a8804105961ae4abc8ef910ce2ac20dcd1f90732420406580c9020604b42bc81710afa12f4512895102aa06e455c80af025a31bc34b958d18c24484aac41b986e21c940b8839902b60ab415c835904c606e455ccb8113310ea61cc9081025a0dc4392817102b60fbc9f8865f0cb21ae4364880b0c9a16dc55c82ad05720d641318b830d3e17f41d44b838d3206e455841fb8d3e18040fd4ab98cbe0dc49f886c910160e6484080cb0192040c0968ab921aa09bc1a6932502a92ae61b893f10d92197c405864d0b6e0e6484080cb0192040c09681550a2251141a6903295632e045588ab90cc62aba5c0c28913412086089882096ff26140c0897c96fb2f443eb8b3e96f71e9459b4b77918626625bad1e52a352dae77c81f11c1907fe0f981ff1e0649447094b69947a4cf45014b678abe2e2a5a4c4f1283e2b86305851092f30e6c3a686f312f1197e2cd859d0cbd244e3738ae0851b0a34489488d8522223401582c696331554ae895db08fe132c37148f18ac623c254dca9b11f12c5620a8f8295f738446ea84f51bfd2bd629292aa92f31fc49ca437786ee25e20f2c1e5210d2a8e1a6833f127d07a679581e91c2524feaad93a491cb07c45594799927e384a3acc4b70f321b8c3ac88e494ab2954a174a999d9e13d47bc45e586d2237449186e314de09b413986790bca1b4c0cd946a94df0d3458a87f092470da4346926b04e20d3411786012ab616da367c3710cb24fc42ac86cf0d92202c326869f0c32248a483d453021e241a0abc157156529767ba84f51d951b761cc815b1b821b74164494f9f9256a4ad389b72602272222fcef91d563b4c4a7845f1c19248606580c90732056c110821f04c606644904a25845240e407ac0f50a19237e1b488de8b6316c450a49ff8992513243bc75f10610b5e43b82d70ace0aec02e95c513fe264464e8a2490ef297443b4a69a60226da52ec2bb0ace11dc002827d12fd2286515930113f121de2b388a105ae21dc4ea95c50aca4f4c7e187ad1066222c57d927d227227ec3708bf6919b53cca7e48a185ae159c15d800514d221dc53795c5139600143e08a5d0b020d9c41a895d1f922284ad384c9021a2332537d5c5132929a613e8a6294cb0d9c4ae898e94bb29943538a6886470da419142d785ae208a4eaca2107da28aa16bc9d505ad21e680a879e85af0b5c52e88790ace0abca878c0d0f09297616b856710f22f84a7e4879857621e216bc2d710452756141856685af159c14189d50ace0aec2be82d714ba1db406994fd1d26151c0638bea94bb1b0452e854329f929765f383ed17e10b5e4ea856705ae13641c2892b018e282a4eac2bb10f2208a4e5c547132921e643c898691432a645524879800a541a40cc543131d16a62a385431545159e07e89ca88c71e944ea432d8212055207ec2bb08c616a44c08af501fa0da42d785472b7220cc7e1933d106a3f244e695c90d721ccc1968a5c81fb16bc00283250a8e56e441a88190aca0da439689d710f229bc2b3832d052203f4a9394fb11412bd615d84630b5226cc4c08af5130215942a3858106d2151c41988351f863f24ad386b92b92273458389d495eb26cc2b2836710f116a615d905c88c70aec231898113ba1fdc2d487f707760b5c537cb4913b1297694589d48b532d3c2b2858110663f0c4ef838926023714a2786e1022616a44e64463857629744c08af514de118c3608b4e94df29bc1be8b1913b22bc44ef4b1987762ca45a4882294df2df453788332b72258c2a28b7b0d822dda537cfc31f7e4cf4ade8b6907762e0a52ec2bb14ba29bc57acb19170129be15d8a6f000a2bd25a7c54313ad29be16b82af16f62e0c2a18389032e24aa52eca6f000a0a2452e4b1986fa2c625a4c9d7071e2732599c31b02661bfc17e860d0a212c669458b8e86470c8c818492986c225721f7c37127fd0aee1f782bb02e2273a43cc95d13ad1dbe2d391ea87df05c41f782bb13c51cbe10c876f29e115fe20491b926b10fbe0b882bb07de2d241b78b3310f215fc1ce857b0e5e0a044d0472f821a0c9c0c993d514a2504c39f8b668aff24a458c882304ea157c5068a0b1426130435e84ab0e5e15fc50488350cba0a0440c89a125060c9c07e8a50969305c4ab44b3382b60a4418d812b114646fc6b88ca3013250ec0e280d096531d6c4184b1982e2001458648279426282c4dc882714192c560cd95428eb312dc3ac43ef85760fba406cc811d9d0fbe0b88a1507de28244068a0a87df28542b18b0d000a283ca1a888b100e0fbc3608a0d141612ac96143ef942a283c37383ef14252c3613e89b8953705a48d949fba4ce27ea425c53b27251bf63758bd68da30c245cf46c186e21b42331c3091095063e54d86eb167d04f61ce91590d82063c37e813d0cc60c648eb42bb85060aec4e546d18da2) (ReplayFast.packedGroup 6 0x469481d8be8833b547c64d857d0aba0674ac9953707b612f20ffc2b91229069606580c90206046c193802900fa07e439381ff02de1bcc37c81a50556259412f42ab80521c9c08d81ff02de05c403e86f30df2069406580c902060c9c9c581f9055640d4a8f819d2b261be439893a112f21774a8d42ab80fa1be4398813b015e01441eb8978834b0e640ad82b30556069447441ff80521cc406580c90206046c193807d03f24dfc80981ff234a1a6497e8b75274107fe014807d03f24dfc809811b01960324081832703fe097ea8d93a083ff05c4014807d0236102419391e52b2610f40ce828b140d07ee3338bd2823700a403e81f9023607ec651814303fe23743ae903b120907fe01481fb1946050c08d807d03f24dfc1cc9027182e2414355868104e107ee06480cb020654820fcc29102560c6c0978ca32a42032408141d19f92074439989ae839b3f240e681d18516209a0e6cae903730a244cc418f912e4e820abd3b70e0d01f62bd834e80af0a44453402d933e0c244d0402980ae00a40b8802d0522534c18d932506860cfc0a6812b21be072c451857d0eda01f4165804124a205bc8a7407d829a0a4418d812b21be072c451839902b61aac8ae894302de0474167826b008611548b7896515a500b602b8291063604ac86f81cb29a6228c01481710afa1db408d8155202e1c048ae810d0212167c0d58f511c263b7c7da8f03005a102c1f295e680af01f4014805702e2055c046857d097a1db40dc41578052015c05781710afa1db4637411b825a0cb40b7407d805205c42be876d00ae055c0a48153029e01f40c7811b278613b40e687f30a5a148c27541cd8afa0f5425e81b9aaf23e620c7c171005202bc2be876d073242040b7818f00a206e426483d5160906e60b780af0afa00a40b8876d073242040c78051037212f43c741b982de02bc2be802902e21db41cc9081031e014406581b901fe00a40b8857d0eda2dac55c41b98afa1db421784231572144489081ec831f032c2bc839902b621ec0d2822f04ce199c350869d144a12f203ec157029e054c0a4805702e20e640ad86b9055a0ae415a8dc1031e05bc0dc93c30da61b2c54d87f30b6e14b4291853104be0d641f1822d004e07341fe807c831f1ae40b88029015e15f43b6800d00a2113c2ee8667031e06e436583d510164f5a0dcc823056206e4558418f82b615e42ad88ab220d055e02b802902e2055c0c7816f023604349df411b9046046c0fd41b983a216120c7d54102120b2c0208155025a208c47881f90b01055e02b802902e215f43b6815700ae063c0b7802902e2208c47881b8831f00a40b8857d0eda015c1cc8109031e208c4788157005205c40dcd541093e07e42c1418f8af204b4840811d160a1324a85818e82af2aac7cc405780ae00a40b8815727ba05bc38283270afa1db47da8fb70e1e3d420b7d1f90761055e02b839902ae1b4c365816f153606e40f4d3c304aa009c0429318837308b4486416f821a0c9c1cc80890332548444b890c82af00a402b815711e21c140b888230d7215f43b694f30b0220d47e48fb70dce16c45224157864e0e642bc812d210247e437283b1283a542c0848089033204741678515099e1b54487822082371c14411857d0eda06e47da8fb70d7a1b9c522405782ae015c9e1810d105645a4276852d23ca1fcc0a4941280af00a40b8857d0eda015c411870511e23edc37386eb16fa291202bc02902ae05c42be876d08a20e640b084f3025a42048fc83b1021205bc0a98ab91d6e3b7c7098fb501e2015c08d879d201a0f2c7bb91e50f3105be0848155023a548c1654157805205c42be876d03d2127c0b793c3021a1b4c1d483bf0aba055c2ae857d0eda07fa1dfc3cd260e41fc296959d25fa051c04587f282df07a435c802902e253cca0e950b077e208c4788581156220dc3bf816e877f127c1cc815b0af204b484091f9076204240c782ad056a3184288850f25e20b3c29b84cf07a223a42eb847e83d300a40b8857d0eda2ae40ab8171005207a455c86cb0da615f43b6875903ff3d440ff81e31f4e115c79543a9a78627fc1d841e98d7200a40b8857d0eda5074a8583a910462ac40ab8f99096e10047a88fb71f1a13d476f8129028e07540f443a98052542ca0e81710afa1db41cc816109e615e4096908123f2032406593890762040c0c7815305721444167840b096e117a0c7c11d059e03d20abc15305721e6208ec08b02a900a6392837100520a44095831b025e4d1486f822d0396040c36e40298052047438283a9155615f4014811d0e0a0ea405783bf0b0a05c44118157142a3e5c144818e877f0c9c1b88725097a023431089212b210ea61b883ef27e2197c32c86cf0d92202c25b86990c9a2134989849c823b0c9c1cc8579025a42048fc87f302120224a904029823a2aac01442b1aaa212bc4504029805205c441181fb8b0a07e655c81d190663efc0e890dd051627d20e8c28b1429055e4198fbf02ad05be14589f5061653220abd0dd112627d208ec1710052208c1b893f10ab21b0432c86b902ae127c0dc816f077e120c23f959d089602a401e83bf093e4bf408e41b9895628b20b7c54312c613048bb415782e200a432c837127e21b2432f880b0c9a127435c83ef0e0a208c1cc8ab102ae05240a982b9037238147cb8ecf1df2)))) (q (q (ReplayFast.packedGroup 6 0x7c402d810d06d207d40978a452b4e1ae4ae48a0482c720cc0308041064e07c402d810d005215f40bb81f5025e058c0e1c5471489058e02d84c9106a3f244198041064e07c408681f5025e291441d95a70d7245a4515412f871a0da47df8fc3205e0ce40e1825e80ff56e402e406183e201fc2b2858100820c9c0f8856510663f0c7df806100ba07e4089c291072606fca40812f05ee539c0138113045a51fc0b141f9a67a07e40fa95bd167d01860f8807f008207ec03081f51371018603088331f7e49944e4425f94de1b2c48241ffa5162d62030cb7b167d016e014806112fe018402d81ff1392217c1dd89c3022e26da100c38915e107fe03089c10a860e246e28af114d21b8461689c280c3016c0148061103200a4457898706be07fc4cb877b0bbe0a143708b7e83ff22bc4c3885f07762d9c4c2837911a90186144805b115e283413a806110be0eec507838f13e9018650a83891b8a4c04a9386e113ea044c03041fb872607ea0fcc947168907d61b48325285506e61448a1283030a24505405b8082016c0fa81f90aca53cc2c08833103a3efc7e18835071a060402e81fb2b52253c0dc86bd255a28e20fdc1bf0e6d0606193933d2b7a28140c08a3883f31d8c46f41f580b60104014897f132a263c1b3895d06461f0202dd4f303ea15942c088351f9207e4144805b142507e62b289b92a5a271c4ae89c083eb00a40fa8561131907d64c789951252261a0c0c2910302208488a4041808207c61b88029115241720e8c28712f9065635c810993962654ad3887f1832263203fc547138d015e087838113f90106020810d0212015c014807f06d20c94a228291032a0744501838103ab4a2c51941d18aca043419285470b0220d47e481d12b4e1ae49df41d18a8e04341b48325288a0a441a6838d136e0e0449580b52841065601489cb00ae0104086810900fe0da419294450522046e4c293012062265a03fc10d00fe13644c385651426160441a88391f921ffc4dc836711d6569c39a8a0913421ae431a935f2ba6281ca23861309621082020c0410aca042402b94f30b0220cc7e18fbf032a284c192811b071a0744148894b24b629120e8d4f30aee56a208dc05d2b7a29143938b69064a0da4148811b28890656020856529e6160441a8fc90212015c02d8195064a0da499294f3070224ac05a82d1071a0d34a104195871a0c941b4856529e6160441a8fc910660654ad386b903720a443da82c70056046a0dcc6bd13f906564db829124b651144e487270235016e4dc95a70d7a2832020c0570212010402e807f0052291c1b48325071a0eb40a3814d00b651141a68291052a2a3ca1081e9016a09bc864851125e2318445d924b085a42f424081a5032a395c71b81e703e1010601485a90abe16044198fbf132a157c014898706d20e3419283ad0ec6265c0a3814d21ba01045328a5e8213042414581b90b4654120dcc28b05122ad2084c39f021106ae14581b8834b1f54a928a62831f12bc22141178702045c16c85192a4d015e02b832502dd043e25580c118f104260148a4680ef13c40ea8601087d015e02b857d0052411c56f817680b7479461282ca80af05bc1c6805b0afa00a4823818f28ca074402b810d0212050c08781ff1a1231ec34681f904e250746258076821f063c382805d021e13c4ab081a523e62aca087cd0923e607d203bc38d02063ffc11682bd07561a34a144057a08e51941c6815500ee04c48fc8057277e1b4c365880b021e305c52a8271124608bc4ff84f1193607ea087c38d29da033c72081ab045a2264a1383aa80af043c684868d00ae398413841ff89e21444a0e90d50b3e4e9a0fcc26f069a2a8ca01869e83e312ac2578af883d313c457081d483a3016c0c785a3133e4c044d8410f821e07541a6867d00ad01de55d8e41068a0a4c03b405b82de0a442be8029208e51940e8810d0286046c03090df0a6e14c41ab872906aa1cac01981cb0c1e143444685b700b6175c4b28441289612dc057897283a30a4409783930052259c8e68155273239048f28857026653b46e081d10d962c7c48341d1aa16406c0f4956103a107a634c84390c450746ac9843d1345046e148812f0236040a0d2c1f115f501de55d81411c82542403b9152831f15f40149047285605be2be802902ed043e720810f059104f6aad86228237057c48f410faa16002c0ea4057a72a09cc2cd950b29da1f42020c3930522018409790df0396259c8e693990d5600ac42b88e8805300a408d81710afa4ef4a2c802902364dac0a980c90206015c09e816f011201040c740578052046c9b580c9020601f40a9805712ee02249bf825511f207a48e990130e0e24149db40578052046c9b580c9020601f40a9805726fe494416588970d56055a02bc1711046157c014811b26d60324081857d00fa0e640a9872702b60a4409590df00ae1bd437d826304d60d6c0d293c315362544020810f10ca188c6e49541097a1a7c31a81d12af208020e8c55d19c626ba0d2c1a5104507363098714834b53cc2af81a505961ae48b789650bae1a7c24f858303a220d20d2d4f30abe47c4aa3869f093e160c0e68834823700a4a2c802902364e1408d832702e200a403e81f907320324065938b020606949e188f903fe097c1d484c9015e0e8c582425f8af64dfc204819d0e7e) (ReplayFast.packedGroup 6 0xe742bd8195005204641ba80f9093e12c425581290576048c1e688250caa06045b990e50e7e2c620c0cc651aed04a624f8555073a15ec393807d030206d4398412390362fea07cc02902320dd40008b5d0abe0e742bd8727032a056c0ce82bb025203e4651948f2916439c0e186fb0dea1b8c09181cf27ce053c0a695d1017a234c617807322f634242d183b7135d048e00081952916439c576802921d20f644328dc90cee08c405980d10d3245ec55e40f980520654000811906ea06740948555073a15ec393815b0afa04ac09180f926ee50149bf81c310960d649de89590466052439f800d035e087455e4129873a15ec393815b1aee4d64348867b0cee1a2434681291946522c8738267157e41541ac86af2b1e053c828419d805204641ba8001073a15ec393819500fa102439881811946032406587710372234c35590e321ca2ef417f937f182620940e795d321ce54848b9819c836b328c06480cb0ee206e487182ff0bea06d2094c55502b604ac0948123017a1b7c3188af6839f4f9c80e41c3a80a53947f341b98aaa13ac27684cd07b61fca0c0c15b025604a407c937f06b243941168771183a095208cc001032a196427d40bd8aaa14fc2258aea800305c40ca8001104615e409691070232070c0c080ff2a821b842b180290b06577441a8fc9137202f496a81b8830306540008823023206020e6c1cd099215e4096850d0aaa2c1403a80d1079a12dc9cb41cd899215e4096850d073242045828075019207e20e1c17102320004411819503f606062bc812d220e1324286815b0e4a155c282818122b20a5c5828075013616aa0c0c579025a441c0ad84c90a1a155c39285050c1202bc455870309d6139c2cf85ad02160f8c56e844f0846026c083411982e2065400085550052208c2bc812d09921434883811922b20a5c5828075079a4c1c6df8aeb039e22b4872844b298504660ca8001104615e40969107099214342aa815b1156082c6df95d10a0a2c14931847b08ce041a05ec28917522eac3ed8bb0800302f4555818102e202f4057855f032a13540b08029038609ac390827505a204ac1448a09116615140518acf0dce2bc441988352b6e1d1419a88091006273c505844508ca20b4335866d100218ec26284c715ae20a43ce87ef039a0f2400081191c51073624c81fe817b02f40c0c9c9005226d43e4825e817b05c405e84ab030102f62af8029038602f42a383b6817b065401481c304d6157c0b0827505a20a2450988b30cb21b9c2c28825106620dc5038fbf101220743bf882f11e619a450583eb09fa19ac33684f70a3e131c44780b5017a4bac08c89a10f4616640e642758f9221740c7426b851228520fdc9c9146a28ac3ed8a4483f31dc498341c38512278a0d5c4af14b506560ca81f9038606560b8956902e200a40ca89e30356150c50581fb118906560b895690356065414489bf28b21584255891b138d097e0b889b884a715b44e341fb906a3f249149459142503f636180fc832b00a40ca41f191ce0c720d5c1ab03e207e60b88a0c83e306ac0e1c289138106ae0e181ab02e22c344e741c3961606ae2a18029073205c40e18823025a420406481f103f206ac50588c5106a20dc7e4877f2452284c0fd86e10dfe1bdc36187230e2e1c5418183110c2226841d98c1325f21e2a0fdc9b903f607fe14389a0835705c40e1882303f2150c0968289139226fc25595dd03561b840fdc32125bd07e6014854302e207c40b081f913ea401c505838309560ef20fcc543051226dc4df892f05f107d62558a34838705c40b081c3200e124450541c3805205c40f88289038507c60ca89e283871f244e44195851226d20c7ca1521ba27d20b7c27d13b9058e25189d2823712ac5194113895627a207ec3072991016e92882ca80831fc4319402982360a7c01482bb008203f413d8987053e00a416b80fd0576016c02089cb2b7220cc7df9435132e0c8c140897c80b7044c2a2805b00820a7c01482bb0d82262a089c11b00b60a7c1f8804100520b5c2af82bb01fa16044198fbf1202044c13d8b291525046e14f804100520aec4bf4113853e00a415d804100b60fc416b855f0b0220cc7df890110ee265a020c29f022600a407e80410a8e0e140ea4113853e00a407e827d00b6046c14f83f100520b5c27980fd0506044a08dc7f700b70a7c01482bb05ae157c08d805b131e25fc3eb89948237046c02d829f00520aec530411b853e00a416b82bb00b603f4192898f12c620cc7df94350042265a02dc29f005203f413e805a80c302fc67a405b8082150c14f802901fa0e140ff4041853e00a4a7e80fc805300a41cf816e80530184014816303e201744c38041064e018402d810d00520da40fa89cb132a265c373811b0662094a0b1c06100b6043401484c9055e25fc0b1802900b601844bf82af132a262c0d2818e82c706548b4412f9406045c51e4113966a045c5a24061805215f468680290afa05dc0f8811300ba01040fa80610a8e291446194371405044e014857d02ee01040fd805b09920c9c0f8810d06d20e34a3281f500c215042a3954109d6291450186e90d96493c05a85e480c301842b2858080c3018402081f10aca20cc41a8fc31f92058c02e933d022627d4020832703e2016c08681f5025e070c0fc4113864e044a0fcc041064e)) (q (ReplayFast.packedGroup 6 0x13e43638391016215f425e87230cf61d4c2fe86a281db031403f80b113920e24065810f137d032e2a289bc818b000403f897e816301fc01489b50162271c96a887f100e24744df40b1ab8a03e203fc1090aca02c4396854700fe2aac1db80ca80ff02c41b385470e5a015c07680f9104a12dc31c86550c9221fc40380c50ec61d1c03f40c580ae03b425b80b106ce151c31c887f100e21d407c88250caa1cb408485650052160cadc805d1b7e53147df856503ea03dc89c89fb02661b8418f91648163042407c802902ae02bc05889f11452028c0978a450ec6397a058c0f900ae02bc076810909aa00a41b687690aae1cf496886c70d9a191c2db80ef0e8e147433d80b10c16075c46380c5022e2ff40c389aa822f02bc08b81cf1cbd03164f389e9018a27b20b7ca2b08ee277a077c0ed01f2015c2ab876925a2191c1b6873d0d9a1b1c2db8617021200a40b78363033a06a40778545193a118a0d4c76906da0e3456f8223292228fc0a981a906ee267a0cec565145628d42a280a3018220120b7c9f313ce0e944f4415781da042407c80292b8a12dc0ab8a450ec6046c7cc4157ab8a27c4097c3631466046c0b7871d0d060e341118fc300ba280c419813302ad03b6014812f01da279496a887f100e247450c40ed825e151c39681090aca03e4000802903560ca40768833106a3f0c7e484b10f0a1f9c0ce856715de27a40df8b0713c106ae09785470212159407688351f921f9c01481fe825f03e40978a1d2b8a02bc0fc412f821203e40d5832903f612c42c288331f863efc4ab89dd046629142bb8aef037e04ba119d265290e280a0fdc0f90652015c014857d06da1da4ae285570e7a4b4436387230c324aa435a88ec835707ec01481ab03ff0a1c4ce41ab8962015c2ab80f906da1da439e86b92b8a02bc0848585046620cc41b8fc30efe255c0d5899a83f70a1c4d741d39c9e3be20e8c66910c1042608480f9000200a40ff81d106521884046822121d2110425b8995131a1f6c4c541d180020742084c0f9000207ec0e995c5132a1afc08441d3800203e40e989890ec615f4057952509621eca0e9c001131200a4000898303fe272c4ca87e703a621fa0fdc00103f5074e00089cb100e1f04076c4b10b05015e02b89c100ae03b40e98565005226d4129893883a703e4ae280ed00ae02bc119854329fa26ca076c05701d906ae188871a81db00044bf405781da03e40008029131e015ca7989eb146e074c5164057ab8a554411e81ab0f0a28b44eb896b00ad08f6ae295510ed20db451c8a23071212bc6c586e9147e27f2076c23d04aa0d8c07682db0d8a00a436c80f900023ed43b1877d132d03b611e825500521b642a180f9000226542b286c312723ed4a7e88330ec603b44ee4255800200a412a836705b6260a12ac02913e108f60ff80f92b8a02bc3b4854329fa08cc4e987911cbd08ce3b4836d15be054c63741ff81f2571405787690002549472f41fb8052260a076c0ed148a0c7ca3741f9ab8a1da450b80a31cbd07c6803877d132906764f889e5114a260c4f984b1033907a680388f5132107864c18c9d13cd073e44289f8839b073411e8e2c839b216c77e41c39e2a3db48a38eca83733ccc7a684d71d3d06d64f589f308fa49ca076ca45146e2eec50140c5895e161441c8793106a200c41988090146151406080c508ca20b40da80ed0c760a1c3f541b5818225220d7c5d70dad06762b287850bdd04b62b1812c832b157c47f41818c4e19d4223886282af0e2406084ab26c2231492787ab0a361b843c081f0826b15b44b1412d86fe13ba094c33b292904963f38a888247049414b411991c227c208ac3ed137d03fe501922913f903e6000905c81ef3f0c7df874881df27544e940cb805226d44f389e911b627c2028c0510acd0316062811525d902f60af80bc80a31f244ec402d8dc206c4182401f8222057407b400182e255a407c80ff000215ec09180cb032a03243b880b501f204640148051025a23ec264850d160a0fa40778153011a1014213842b03d2478c0f084ed0d7200b400f40ef80a2048c0ca84c9160a00042bd812d0a1a0fa41a786f911f6032c0648771016a046407c80af09aa00a4a9083030656076400f86b909da43a448583d51df2009c07785cb1ba60394710401faa8200a409a801f0b06158450581290fbe3f243998a32825351a41448b36803f55040148135106620d44048fc90e6628cc00f8a2880a300040918195019200a40288129011602344a8825527b60a5c1a693a08253032c2bf80c90ee2548409492fd087e0f543108255004e0a5c19541298e6215ec1a786991936095401393db052e0a6c1a6815680a3000433f857b069e048c065819501921dc407c811900520dd41ce805102a604a49bf88a7069a0bb41374129a1ca551427640518afa03e425e800116ba15ec1a78123019606540648771023200a41ba80af073a1c9c0ad952102d204a414b86fb0dea0b8c47c88e907ba13b45de80508253157caa08583107e1e0c1818029026a02bca02937f0cce439427690e91df2393c4dc9469138e0edc592412381f20464014837500020e742bd8727032a15f424493bd194604ac0a1834f05de4dfc872822d09da09541ea95790afa12f405794548233516400040f982e2065400080f9039a122207cc00116ba) (q (ReplayFast.packedGroup 6 0x1840658171160608044c14061808e278c0308b030516044c059804713e607ec000805104ae5604aee86690de2240a030c0b3008e27cc4f1837f03f600040288af10a82150c0ab864313d6018435c866313c1011e077804702e207ec062881b132a0e240ea40ef81de011c0fd87c91036284a077c047018b02cc0d48a44808f03140ce80ef008e00041b981fb0cb61f240978b9513e901861b9855700c1011e00080c510b200041b980c50aae014402380619fca2364363880b00c1011e0fd80ef0f9200040fd8a09159e20cc7df804681df031405981fb01fa20cc41f80ef1f863efc3c18a0505f24cf40c78171132d03f605981f50b0903be077800100a202cc14589b10cc252ec436880a81df000405988591429031606294f301de158c2c088351f9220cc7df80fd24ca03fa07ec0ef018a53cc028800103f603f41ae837f025a4a841868669297604d207ed4f30ac61604419805101fa283418f946f02e2263a07ec05101661df4509831f28de05c40f840ef818a02cc51c816f1489031606280fd01de07ec3e4811b023220ca08dc9632b8a283208cc0510002089c27980b31f7e063c1c6902f030d03be0fd80fd0f9203f402880c509e6046c000845104ae283453a80ef130d03f60fd80fd018a000408c855f0b0220fc3c18051016629d463f899681fb04940fd81190166157c0f08581106620dc7e1877f267a285405980fd02e22a92092c0c503f6014405984f3142a046e1b680b30002089c7f2866525fe518c48b915d0b2a1b6a062c051024a5544062805d0abe160441988351f7e3f2408d90dd000206041ae837f025a4a841868669026a52ec07f4135935204d44d74181818a5544092805d0abe160441a811b10663efc86e8fc90382060407f41c1824a0174506813514250606092805d02363f24028831f28de05c43c4411b8166291409a8180818b046c0fd87c9023655442b1858110663efc0fd90dd0382554408d85630b0207ec4198fbf0002011e0288393044e031439d827f008e074441741c193ea014400082272aa2158c2c08833071a40bc7df81250166061e0b881e882375544028800103f6157c2c0883f0f06061c08d82f903c21cec13f80470516430c2e481c083c302cc50241c1816626c20c3c00101960142030c65b0c86089ca5d946280a307ec0308171030e13cc0e08050830f061c0e0c1e103820a0c3538a0a83830a0c0e041e182e201820e0c06102e2046a0d4c001103616ba030c061130200042d780610382078447789cb10b255d40d4898283c30e1c40c8af0838301840598996832b0a0c548406180c200042d781950ace07044ee854706c907062b380b310362e6a0cac0010b5e01844ab87ad111656f44ab8fc31066043c2a395b8821f02cc5224061821e01840fd8195033b2164000419589e601440c340618002043c2d7885900c20a0c08dc0b31429043e087818700020e2408d85ae830f02cc4ef410f821e23320c0c0b3147105be09a81fa821f15f40878163ab8a05da08dcb4f15e1046605985431471043eaa880010b5e0804059816e81df0e24390856502b2150c26087a51b8a24ac95091cf0dde02dc0c040b3816603bc014836f000a061c5a682ba81df046c05980ef057619fca2c8001000a2d34581835b000216bcadc883f0f0657bc4f08001057652ec145899c81df02cc00085af01de043c33f92b7016a046c4c1855f268e3f0c08c411b816607044f1410f8166159c00080ef050602cc0e084d914fa0e140878baa81df02cc3ad889b19fa03bc2a081e10acd030e06189808167046c0598557032902ce0fd82330166061c08d945900021d6c1ae889b19fa15040ce8162846702cc0c3811b0b0a20dc41f877f0f0656ec1bd875b28b235dc370928f13ad02ce08d80b3038200041b985b5181902ce0fd8187023607042af85851066202400083730eb616d4a2c80b30cd228244e788fd1415065644d8000830f070482e4125800a000208dc1c100020014411881b000208cc0c381250236161441f828b0cfe1e0c2d194bb05f2280a092c125030e0704002807d0dc2208c119830f0af60d74adc8195106e0de43bf87190c220a2c4d78a0302560c84a5394810fe5061e2e18232824b08cc2e1812506ba272c0c380b5108d04960e0800510460d74adc8195106a0df41bc8fc9024a0a2c5a88a588467070450941ff844e0dac80195b50729030e061898c83f716bc00041f997de030c05f8a9e838305c40e085a1000107063b180010382034c63441cf97fe1b9c3758a0483573f2453641a98f92261a028c051139d06761bd8194830f15941be891881df0dcc32d875b034203ba0abc5452a821944aa8412f8d721b0c3a08557141902f605e8aea822f155436f41098726463a07cc56f111103de59182fa80af14bc02b40ef8eb6194a076c36d15bd032eae282e0818b057453940b18ace2d9203fcfeb10a500be208802e80af149c253400180fe000405880c512fe15940658057138e00a44da84af076d031603f80570162032c0148b5716561f9c43f8807118a2d4a02bc0570aae03e403f80ed0f9a270c07c836d00ae155c076875f201e13e43638391018a02c403f802901de1474391867b0c2e1d4c30581d7258e03dc24f86a281ef1594065858310663f0c146933d155d03be07c836d00ae155c076875f201e) (ReplayFast.packedGroup 6 0x3e2051c3e32be20f82034c8410bba21ac270844907c5011e1c98046804300840768000804300843b181f100d2089c0b8838b06d609cc95781cb0146060c14e883d04ba433c3348e5101820702051c1cb044e0e2c1b582b103fe02940a5406982e209cc03480a30502063a051c2ad035501a607681d500c301840d581f102e20ab4139406186d6089c0518d8300d20a74030407d83c201f413d40ed8ec6008203ec2df04e5008e94c8c8e804300840f883910b4239ec07640218e860dac51f80a2800309ec01480a3000201f401080230d7e097c13381450339008e0518021000207c40fa88bd0a2e008a051c171005209cc13d81f103c2028c14b8a7b051e0c1c89c924f03ea221c05f87cf03560b741c6822303620d8c957808281ff1d9c0c540cb80ea46e2058c1330dee0a64883815680430a14010802f0162032c076c1d5050206aa058c021064a07d203ec1e106ba07d2017c083050e0752010c285004201f4014802e814709ec37481f0805f5714017945914ea02c405182892b8a07d2058c10f03e9028e000822504aa08f40a28186805f57142ac80a3113607d40148001005e0a0c1ae827f035205140c740a3ab8a03fa03ec28502c60086142807d005205dc3b4836d065203b401083ad068e028c42c865b04a221a44b781a1246a409434281d727ad028e0bb8329015e028c06980b104a60cb470b425384a609f414640b1816209f412a830704d502c613f8307016101f603e8284866b0a24041407d82e201f40fa8001066a09ec1ae81c1028a07c219ad459050606aa03ec02903c100b61ce822700fa19fc016826e8663323c1364233813a0d62051c2f9014608ca196c0bf018206a2192c28b03a90b86538918885b754dc16d82e11bfd0c8e37386fc86031b0c51b41e58b3e23220edc1e524ae1aec0ed893683d30e4c18040a3814607a218ed0652abd0c4617d8b0e861b17cc8b8430593ea1ba450a42ff85f2282217dc8bf009a3f320cfd45b033e4c220d1c619034500be01780b085f3028c04142efa93e3222172c04322210b8e83683e100860552170c4131c1d0b6e20f8b1485b33c5c79484f51d810abe91b82cd0bb20aba16bc6eb12250aee79a8f4108b6390a15cc31b26410ad61a9839684031b9c1bf934a83f701248d341df8a06169429f4115aa6a32aa041c08312fe05cc0fd408383f6020c08a8761139104560ef857103f605d44dc80830ece271c45e89b72a5a04544d983890642230c2e3830f1369020e04189b5040226e415a8c7e810708044dc837d02c207ec15c8573216e26f415d854f124a20c408684c912d226ec4e384e90da626fc2a683e30ade030404180e529da010c6e842bb83f615cc85b80af057612ec0ef808d296d0aee4e081fb0ae642dc4de816113760f047bb83e1137e53b4a0442b9938608044dc82b913921b9ca1b924f136e02fc4d9828b16ed0ae610089b903f60594ab542b58fba3f0c9fa89be840305d40fd41df83f6077c0ba89b883bf0a2c4cc415b89721a92034c17500d20ca4192815302b6077c0ea415b80d20c7c8ec815a83bf333c15a800b10ad056e1a9815f02b60e34137807380e6033a034c0691ffd06160c2885706a60d0402a8635265d01a61a983410a66056c1c6807300d25194607876b04de1a345458d0918ba077c10092af2b390ad666794731ab230ec0f38c2285670d4401582c485630dac9fe4001852607d40148001060605dc0958283061e02c2149c029052504ae1c981bf0256534ca418971053203249628c1310150abe02683e6855b0fb40e042ab8866010c1f240018002191214fc00110210a6e0008bb8852f00045ea429380022e92146c00114ed0a160008a4084ff00045b8427b8002280213ac001147509ce000899284d70004598426780022eba12fc001177d09560008b3c84a70004533423d80022d6a119c00116a908960008b468403000452b41fb800227120fac001142107c60008a4283d3000451341e1800227ba0efc0011625075600089ac83a3000425941c1800228c20d5c00113b506a60008b8c833b00045db418f80022e620c3c00116bd0606034938c82df164422041578db21ada0a8c65729a104e64b79332826b1d8483e412f8e521cac2db412d9332028c4d2412598d64fac7ee411b8002286a055c0ab15021af454140ab8d7e02aa08cc2e50d7221148598fa482272aa40898f8f08363db2089c41f2aed043e00094de81ff000459040fd81fa2c2435f8ad081fb1af43618ad481df1a4c32040c5a68216da059c56b02b21c7c2a584a080c352ec0df832102a2202a028c67f073606fc19082252a6209bc37d822d18261fc2023c1bf290900be0008283175d00a600081388037077c017400584fa2d02000c01b018a0004023805100522a54113839902b60dbc9c192cd101609cc9e6865b2a8218d4002806103f6157c55595dd0b061bc441a81ab1405006e000804700a200a454a82270732056c1b79383259a202c13993cd0cb65504002806103f6157c00d80b3181a160c4198fbf031d0316000804700a200a454a82270732056c1b79383259a202c13993cd0cb6550431a81fb0abe02cc6028583106a3f240628a6d021d03160008051005202cc00d8a1480c30dbc9a2812b0636228c307897a808f0004014805100364172000c051000207ec02380b313e6))))) (q (q (q (ReplayFast.packedGroup 6 0x34c11380710d1a04a44308345073607c40aa808100a2144460585fd027902060aa8021104606cc38280ef0102043416b955706d907c6012802d03aa42f400b807501a60084873822703661a34430839b00e202d419592cd234a2b0c411808105ae25f492789b08103208c0408afa83ab00f49f24025800200b40128153007a023c4b7806d00d612e40ea80e3101a1e543e941d580d601b47418e6f1cf2399c15a81e305a62b6a0c1ce831d020a64744407d9cfe3a041498e88804b01f40008021005a00944b784b9162d00960d580df10922c5c25c8183015e089c012942f067637dc6ff82930b22383c3478695108651e20d5c09b0516065a03ec0011b9a03ac74184b912de01f473f80c7052e3a243dd8e8080fb48ac438859b206a3a241558e80804b089c23a802512de0ceca1740518262575a017ce490526392a010c175000309ec0f88021035600b4014807d04ea15dc000402183e209ec01681ab0042076402881d4804309ec010802e83e309ec010827d010507560ea8273290e07c21b3c02d06cd0dde0248373a9da041a1b6c36d01d637ec1478e0286db3dac7bf82971c150dae1b793e086cf034c12341e19c020a3c704414583c20d9c1b581450d862b921b5cacb05124a74556436783c20a2c14383670d864a745934367850e0a2c94e8b4284f700b40bb424d815e52da0fac1651579078607e828b1759063e2f4824c82e308b411380a8805b05cc016412b8a9e1324948818f0a7d00b601681ab02e20a0c0fa402d82e605c41b3802d066a07d2016c171025607d401481e1000200b413d436783aa05c414581f4807f2a3c04782e5007a4f9c01f405f891e17cc02f826120ed0d962b9904c86c7058c06b435f902607421add3c50b4e04f21acc4bb01fd0b6e87f82da86af1ae47e680fc86ab057c0ae895086a71494630926301ad0d465168fdf14650d3e1388abc8673010c15b83e0865b3e247ca828f1ee50ade2a782b6865315cc0b59290864b29747af4023868e0cec01142018ad20802186c40b0c290c1e20583c885bf102c1e342dd88160fd216dc40b07e5074620581d0818f107406340818102031a15ec4ad018d0ad625480c68567106c06342b18832031a156c3c3018d0aae20b80c6853b105406342998826031a14bc411018d0a4e20780c6851f1034063428d883e031a13fc613018d02860508f82833f0dbc0cf426986aa0ad208ad23b0229015e29e805680bf017c18641c1838200a2131c3430565080e2e982aa83af04bc4ac41cb8ec21eda0dfd19b2b82044a0b6c5d3154105ae2a78573165e13247e6860909d240d4005806882d3441c264896081a340a410b40cba01e24c439c40c99676208c968805c817f13243f19107024e02f2050ced509ea3e9204dc09b0142292204dc0bf01822b0204cd2e90a7d024e57a92a3090a143c2248b9680f71404283847880c3141408c40538056013c90490290846014c10185e10c1a101c03d8093020e02641f380c900c24054091802701360344065916702d1034602780990bc20f9c30684072052108c04980d1020d05a629f816d01a50186904860d00f603440658155020a138c3b888f90136406c26f878d050a01840bb40cb828605a4065854f004205da065c4eb2472032a068c4c922d5032604c85e1009e0f9c01592090c1a101c814842300a6024c083807b21d24c640148169050a0324065d03709c103264b4916a813300ac2f0804f2412183420390290846024c083807b019643a401490cb050a026429f901b0892112c81b85b7004e03440b5816918e6098c15e40998056013c81484230bc218342038093019643a401490cb050a041c29a8099191a45aa04cc0cb21d2013c30684072052108c049810700a6080c03d8027013205ac0b480c92036405427f92188133013c904860d080e40a42118093020e01ec0138099019643a40298203037e0af413480d2837f041c0aa850122d5032e015804f241240a41e6860d080e108c02982030126072c0838193037e007404c809b0222032c32e8af48197108c083860d00f6032c0eb850702a9075e23c853f117215441b5952102ed06fe30684070846041c03d80cf01a206fc0eb40cb884645ac0834093809e4824306807b0bc200ac13f8093004e430c9c780cb08f61dd480d40cb89a2134c0658a2e850b183403d893284ff1834203902908462c5a070d35701c2256c70b426b85122c6a133c4c922aa14fa12fc22925e5044e0898441018d097622e92b484ab154c014425387d6031a11ec693216d089632a86e3025e536a111c621011a06ca0ffc4930dc5075e0b981710525072e78980eb01ca38f2070c0e101ba36e20e0c3710ece4ffa0d9c43f05b6031a095c321025506a615d8e3b08b238f20d0d593018d06761e080c6831f026c4a0418b8ae6132408090a70e95061e32e84b92b9d03e62b98ff501f1059e7da8fa70e1a3eda0b1c5252ba9055e2b981b282970be44f3411ba72a2af2063c11b02ea281c0638a1d028b4a7419a40c7818e281c0ba811a821f48c4ad640c7821e031c50f410f828a043c4c441458506274414589a3028a0a244fb94bd137505162b888bc821f05cc08d40c7818e046a07cc9270fc64612063c0c702e62622063ca1902ca27441c2856f018e059c3d5878102fa285c24d86690eca0a0c50340ed888a) (ReplayFast.packedGroup 6 0x1a541b14165a0521eec2ff82fd18161bdc1638964819715cc06590290f760bf4605901112c9032e2e885110a1a1bdc4b28525019500be2b9813306a6164c0a98a8d0a22575c37b81a5005e242434a80ca805f15cc85b81a50266054c54685110dfe1bdcaeb817320fa0b8c163872300264a7491a833d015e316488a8fe302ca00ba0d2c1330ae6054c546850d0a7214dc29a85110dfe1bdcaeb817506a6164c0a6907d2026259409486d90b3a175c14893c509720dbc62c9115057505960d281651d250aee05782bb005e04b418982fe805f00bc73142c786e2004a118c31b029a259c165833b2be61cda115c31b0522071409982b9239a1644af982fd01fe53ea0e2c573063604cc0869291151a0ae2087c1730dfe1bdc18d8291026607145298349069608ac014810f021a0ca2087c01329f6043c118958912ca05340f042318336064c2db814d03c216443498587015e2c72115c31b26c5071637b86ff00260c6c1488133038a05aca4b8621011a04340b781b300a6547416341c5a3f20a4443981c5004e057c17986f70dfe004c2b9831b006600a4896822b0462132427f81a329f6043c0a681a080271d9c00942d7800a05cc0d241658042030419a8a0a82c30be45104005800a03b60b28000800b05ac0108005104603b41298001160203040b080d31d0103b601080ec800b008400280ed876a282a002c00109720014076828313a503b6000800527ea3f0c3ee813501da0d8414195ef139903b600087610aea030424f844519ae1be437993f50f561e042b7849b0cd21d5c19d85c30027154c295400580420b6c4e78021000212e40098be3253a0012009c021000215d43b0849f01da004c33486f90eae0cec509855305ad0b6e2b78001026a00840b080d30aea12e40ac849f0e3e273c504907b088a153407687a70eee19a425f88792b550b5e24b85c085773d4c79b82931e750aae03382da838f1b8c0e3872e852f0f9c08942759eee09d4709428d8db23e22056d1a92a7e02b2135d0fd0f3d00161358004850f15448be42819f223dbc1478f84847f08fc04141f99ede3bf47c28e8b0fca3c8a0cbc1f9032e3f7c63b898e84fb0b4c76f427b9c262dbc13ac2971f1909ce85e9037090d09767b18e05052e3de212dcaa109be09562cd81f3002a40d2128cd6d051a361a0f0c5910225006e0f0801b1df108de0af802684670c044f8422b846614fa00dcd7d1da238247be8d7b1e3a006c7b441e183c23d8414e8df883c30acc0f041a9857609740d441f38b3a0f642274177845614942a781f302ed08ae83281f59eee3e641598e1283e72c148ac41f18632084c16540298a4a04cc291850d205200a42a785250266148c28782550b1a154418d82e303e2044c4b2858f16660a4439b833b027a48cc12641f1805204cc1a941e3852209ec3118369062e556a0eac1b30b22384c7c682ab1f4d06ae19d9150830f18945fa40c5907a03120b5c4bb0001037e06f80e31c1504a6270951c81f3153c1998fcc81cf039c07180ef95323e5a073ce911cce13d474040e585423aa206dc08b010e08aa03cc6d9023101c6010807102520a2c14089ce80e300b4000816500e20a2c4be828b051226c44cf80830ae24a7445e89ae80e300b40108987000200840b289f5142a4a04505402381d603a46de40178046005c0388079010339340758dbc80f303a40728e0480e3008c00b802d004a3f8c70d80e915fd009607180db1c99008e0118001002e16446374023805a3f8c0008021002e01e425c8023157a01c4170802501ce04b403ec02f1cad008e000802d1fc6054c010801700f2008c040868b0d2a01f40779367092a04a203ec6951fc654acaf98237035601f2040c001253a00b47f18153049e54acaf980f90356053403e824f05d20dbc128834d06b501e603c8fe3010101e602880790972093c85694ed2b2103be60d833b203d020661f91e700da01c4127807989724102038cabd04e212e4012812d2be9008e07780172b2201c401180ef002e008400095f326ce507c07386070c16249c2c881471046096c0508ab3005e07cc06d82d71d2101c601180ef0002005c010802d00e205940d58081236e1324411959102a601e4094c955134102060a6959080e3042c01180010a9e00840388081104613a40a180d6821712e40004081804213244118001097201c601180ef002e0004010802d00e2020406d81ab04e203e4afa4081802e0004010802d010201e40a9959081f308dc113833080f30a2c03c8253141501e673681e31ce9008e07780170002008401684f100f22af40d584b9253a008c2648b0123365704645808080470004010801701de01e455e929d097200b40d584f10a9e13a4273810b021a48f4011824f0d2e1a542eb864b01f22c048cd8935010103e63ec8081029a322a03cc4f10a9e3174424884d04e2005403c8573099222fc3f186ed262205ac91e85050d56113c23480f9049e07d2077c0b50002008401684b901a605940388081051605944c389f5142a282c6a287ad111649c2040c9a112fa26c44d2899f135e0d842a69437208a1ccc41186b9117d01c694e8051957200961438082802f00b40128c21004a00b4a7680010972000401290e7005a42f403a81d50366005c32e81870d42174c8fa4017804a00b400090bd00ea07540d990e7002e)) (q (ReplayFast.packedGroup 6 0x122c7488faf01a638c406791d704ae39740488f2900622e9a095c001023a051c0a98f4f02ea2cbc411812b079a10c421381fd1f1617ac7cb813d134e12342458e9123ae3eba09ecedd1e9e3ca417e82d315b21294155412b9dba3d3c021808f00de01b47c58f2905fa094c16981eb15b504760008d93028e054c7a78d95008602341f183e5165e1c4c7d9919b1f160a647cb858908ce1382087c1812179032e0ea8000818f00042b9812a815b1ea4562811280fb002c8d340758aa62bf202cc4d101ad012e0b5843709fe163c2b9853f0056012a029c76702ea04d402981330a220bf487e8c2d00f100ee2b980130266186c31082290d261a3401d851125e20bf428790fd099e1fc462f403b8d1a1a4c00981330452188430d876702e61bdc4b285b705ea00ec06b853509a218cc9a08951069a0d1c19f822f02aa24fc605805880771a4c34682f502d60fec2128405019e163c2c382ef020d007e099801302d61d9c00f8a6b02ea014c01d869e8097163c0b58767086e05bc2f18505029a098c36c403b8266004c02582fd0dfe1bdc371883d015e00ea025c08b05ca078201dc13305fa447437b86ff107a1b8c0ba92c9007646ec03a401f82660bf437f86f70f0e57ac09a801302d6012c00f82910e6e4f141a586850c5e163c0a685050365012e2b984c90a9e4c44342401f82660bf4af5804b026a004c0ba816b1726007a025c6ff026a15cc27f86850b1e4c4200fc13300261db4029807d05fa1bfc3c395eb009615ccaeb80d70a4a14d429b84d1003e05540438951010602b434484951342063ca7c40ad802605ac3b685730266014c03e82fd2bd61bfc06b85250a6a1344aeb8537003e05544a88083086e02c434f86e30159020e30d86930d1a0bd40eb407d8ae643f413595d70a22149429a85372846007c0aa404b80a6004c099807d0096047203ec7a90266004c0b5825f252e51cc65381ac80eb05cc009816b01a622fc0a28f4d1d1e436406e90da80a7004c310808d043e004c3b6816b0c4202340f081b30053014c110401b839a020a009c0010026164400d40138052000400d801302662cbcaeb82fb117e1bfc81480cb206a57ac00a804708ce00cc1b24047917e3f3417d8573006601f2014d07d00261f0c099800102e605d4014815304622a3428886e10dfe011c7da806981562eb411983610d7e06d2014c01b026600a403a806903aa09ec172955680eb00a400d801302660c8403a81d5206a1bfc0b34075a072144413d85d3234901a6814813f206900a600d8173002604cc0058029029e302c599896d0b1a01a402281d52bf640a401d40698066034c148955704f640a417e95eb0f0e00ec282813d032611ac33740298016006c009813305720554190802900d251cc25c869512de093c8de827b1f6a40a40ed835680d3002c0148044808f1c8c8de40459c262dbc0638fa6805357ec2399557237a075481481ed01fa3ed200dc1330036008400085730202055c1b185930dfe498c2a88029206a05dc0058c0b0146044a00dc01b026601a4288807503661a4c34686ff00261f0c26492910a4614bc27384eb009a174c0b685b7018a2afc17a80a8803704cc034851100ea06cc349868d0066004c3e1801b038a068c023800102e615cc06b858f0a6a034c319833f021e007c0229590838b04cc034851100ea06cc37f80130c46174c19681c502ea1da40f1829a838b04cc28886ff0c4600040a2889500a1006e09980690a2201d40d980130572055419082e7234a08442e9801b2a9603f40d0c767000101d6099806900261f0c0a980750112021400083532bae035c118814d02ea14d426881a1004d06967a382991e7106863b3816521b2068414782991eda3e8c7a38ead031a4acc5d682a5090a029415a82891659068679c818b9f121c4c7c141658d1a1a4c17a81a280eb00040a9813300d2004c0b995d701ae08c40ba807500da023c172816480eb1e1c03a8165828a0cb203acfe30406063402187a90306023c9598af52b3a125404d83930fc101a6099806902a62a32034c001026601a403a811302e62cbc3b081650b360ddc1f24165965e40a4167903500160f94959859d0d3e07a43424075826640a403482fd06420c7c9788c610d1a1eec2ff862322521a4c03a88d108fe25bc1228abc80fb41b41f181f309bd01a637f802f859e2c5a009c133002600cc00085730b2200bc59781c525221bdc37f9263206a002c034876728cd01a6089806900af094461b402f802600043b38013000216442b98173006604cc36c950b05220c6c4a5802f029a462411580d70a220d041b782bf0a6a133c809911d12ca04a42ce828116f202bc02b8fe3030601f406e823f1df1015e88a90e0805f1b6418d8013000216440998155233a044c0b28af2802700040998573005e015c2a78101220e4a4437b86ff205240d400a800b01960554086878700261b5c2ce95eb0066141425c844e819713242b98133220e153c18d8a97029e062c15b4057805e04cc02b831b064248d497f90f90196144443581a081971b642a992ff246a15cc81480cb0a1e2b1c2678337201d032e81a80150aa61c942b985c1068206942824057805e15cc0998155233a032c0d081132052163417e86ff206a005460582c112f60d241a5850500ae404c2ce81a5a16e113a065c0cb02ca) (q (ReplayFast.packedGroup 6 0x16e0da805b016202fc2cd890f0292026415540bf8162011c02a81b501fe02fc0c0817302c60aac293850b029225944af890518c502fe07f80b100b647e40238055036a03e408285fd2872259438180f50c46133c0a4814702624f7499d80bf004e097404d80af0045041607f80b100b6011c02a81b50a22142c8aa814902c6133c34686d5120a18cc07ec1a300e103e607f91f900aa06d430b80f5025e05240a38131087202fc28591550a72058c26781290d1a16dc4828632817f06d42818965059648dc04d904e8163016c0da8143055614442fe8099830203d202dc04702660c6c01d82aa808f040407f8181008e016c04c81e1016207b415b85fd0266524a058c1b50bfe1094009949302d1026602380ff00b606d40a68143220e0adc3048425005d016e0da822503d2050c08688d3220d011e0238225029a044a023c0470992016c080818101fe02fc0588147013102fe0da8149220e1824a49831b21c502c602385dd09ca132402d818f036a055409881270a1202c4015904f009e02fc0af829b0a7e0fe422685b70d9600a40d640c7831e0a6c02b800d188102c6023822109ca05540998070808f132402d805503d207840a7814d008e0aec009802900e1011e0f0814d0992016c058877107f6015c02340b183c2050c264805b036a441c3048105029a08c40f4818f002a057c81a83d3025e031c2828097020d026e08e815f1fd101ee0da8147080a1432030c1b524c6315a02dc0d7028e06ca02ac07b028e01543498405055501560fe807b038a03fc07c8021043e023421b80fd00aa195c02840558d1206040b6808d011618d402a814d044a04bc02d86d9252e026c2db862b00c1026e0a682250db2021c046802d004206d426780b118ae14fca0f86e1206e1254034827101363a3a02dc181011a022c0a68225036a016c2678c570dee08ca02dc22507fe1b5402d4233a23a1c0c16586b3192653ea07ec07b043e02340fe862901fa16dc0d7807081fb01ec10f808d0042195c07e80ed157903f632b80ff004201ec0a681c5044a03e40a381570466176c1658375036a05cc294821f011a07f431a805503de19c409b8951045a44b424a80fd133a3d3475c8f068467175c809422589920a0210fc07b028e06d410f8ae302e5087e0fe807b028e06d40098181231203d20fec07b028e03fc07c81b503fa441c0ab85110d260b1a0ffcf951f460ac47b941fd838a4bd430485fd057d071603d81470c6a06d402185d9038a015404c83e72566144c236808d0a22089437f807081330adc56e81fc80f703e40da823303fe087c0d9805700f6063c264803308f20264856407baa6a4acc172803300f5087e0da8693020207543c741ff8466176401681b503fe1a4c11e810105f507fe11985d901f200b431a81b503662b9c1fd812f048e05b402a81ff01320f9c264853f206e11c408340298052087a04cc1b5001a0b942808098848f08cc07c81b5020205cc0ea82e3246e0554099822100e108ce0da81130d26075401694b71842091a0d7c1330dee055a07cc021036a054c0a7814901fe0bbc11480f90d26173c31081f30466055c80981af107a09320d7c157036a08cc3e18d9b0d660cac1b782cd049252da07cc15302920bbc11481b5022606cc2ec83fb025e03e409d86e31a2207fa07cc15302920bbc11481130bb204bc0d980ff029e00b401081b501f20c9c18d84f1035e02bc6cd866723ca317449d862b0c5a04a40f0953307ce53b413b8abc835f06d441e836f099e0b9c14a850f2926078415740f982a6044c2ec82ef029208a407f814f005a06d40d7883d099e143c07c82fba6e60dcc1f341af8226176407f8d9b035e07841f394ed015e041a177c149029e054c016802100260bbc02b81b3022603fc0da82fb031e07f426481e104162a1430486cb0e9e138217dc11300ae06cc0da92b3246254d4825800b0cba11b4112860d043653b44248abc85df054c0da86930d0e04040ea831d03e90b9e0da953a845308a457342e3809a4122170c0af012a3ef216dc1b509c10b5e7d08f9305323e1a163c6092a160462160cf391e7a0a3c79942bf80ea3d8c7af82991ed901d603a8f7905263e3a03ac28f05623e0a000c0750001016602c80008097012c000405380a6000201dc03b0001007e00f8000808f011c00042bb896a000215cc2d700010a1e1438000826b04d400042b7abae0002155c36300010a7e1ac800081af035c000429b856e0002142c33900010a068db8000828b051400040f981f2000211ec23d000109ee142800084d70ca40004251a36a000211fca7f000108ce44e80008397072c000416382c60002118c2fb0001028e051800081ff03fc000422f862200020abc1570001056e0ad8000845724f4000421196de00020fecb2f000107ce492800082fb05f40004101820200020f6c927000107a645f800083c718fc00041e19f9a00020edd5cf0001075685b8000839b4a7400041c5a19600020dac5730001063e2a7800083031d8400041778aea00020bac76b000105ce2c9800082df1644000416d8b1e000209fc58d000104f62c580008257154c000411d8aa20002022c0010b220112018c043006204ac1f24031800204740a68eb5028e3b7407881531e9e05cc02180870862109c7cb8f8b00ca07f4018829f08a204ac1f34031891a) (ReplayFast.packedGroup 6 0xa3c025805300b600ac02f806100e9017e20292632a5603447cf8acd00bd016e79084051e2d014e7d084051f0d012e74484051d0100ae130848f04e22db2012cf191f263a9c767880d1d06018c2f980f104c243bc08f4007800e01540018083029a051c0a9802d00563f1c01280148057101434682aa804b01540a381b5016a009401e949f012a04741288b79119e14f497880db0a1900567378e791cca3a0c7458e89007211642f681eb074d001e0a3801100b6097c0af800d01fe0154001814d044a054c016801502da1a3421b80070056094400d810f012a0b8446780db00f100ae04b801a800f057c07f82250056025c003402b805603fc0da853f0a0a133cb0b8118802b0aac21686a4800f005400681b50a4e40dc978862f013a05cc3a6868504da06ac1a28c8f29f6069a001c14d044a00440a38153005a00840368b49002604dc1aa89510006475c8428607000e0154055842d053e19e407686a500a61b8437b85b7009614ec04b8aff0036081407d80692482014207dce5b01ba3a3a00dc24f003502ae00982ab0d1a10da003c011028e2d240b58012800705340a38011169204dc009895101220d54168808302a613cc0018eb11e963b6401c80f1000e10ac2888f870c160194055400789e601547c98fa90b8a116416f87e90f36047c03280071f0d000e0a380111692000c009842b00aa001e216869e8007051c0088b49029a04dc009895106aa0b440368083044a054c01084f30a22035c37094230c160bcc17686f7097e14dc00380031e723a7c03285f101eb03c4079d10105b9001e116805124820aa40a286d91db5000e116809100da000c032805124820aa40a2828c80070b440558ea50be20b743fa87f9201a40fc876811f000e000c07980f51d321734a21830708a2152407d8eb309b645bc40b85d70d52061c75740fb9d321ae415182cb032208d4057814b1c4503d6465843702de3ada055c03901e2047c3ce90ed0f2e1dcc3fc87790b2e05e416e8ef7040a3e22041c011028e054c0a684f31e663b2c75180f101ea03ec5a4801301563d7c04180651ee2047c2f890ed0ff20b72041c0fb0022475c04140ab828e004407d8b49002602ac216842b23ae02fa07dc1470022054c79980f5029a3a8c76580f109e63c54031811f0f421f140e184051d96470c7af40f59d960b441698b491e2902ae69e814d1d46051c76581531e6634ec00884f3015604fc21580132a56046c2788ef50a0a3c540ee85f71ee902ae04181471cfe054c7998011029a01547b180ab01ba3922055cf7100de3a8c76584f3007a02548ef8f6d0bce1c447ba84ff01f602ac1618f14815743f427882f3026e2182041ce7f1a7a054c7998d3b002202ac01e821100aa025404191df1eda03d406d87111ee903d60b68f7681b7051c01e806f029a13fc07d8011011e18140da81730a0a4c443a6809720d61a1431b80db068a09b2041c055007a00440a381b50a22035c15586030a4a14d45bc896f293e023c04184368157392406e82111ec502660f58c6c812b02a4057809704a1022646b830f1341018628885fd036a026202dc00d002a023a008c011011a004c0428089028e06d40be810b008e016c1f2859b206a03d202dc055002202340a381b516f201842864011802205bc0468013010a02240a381b500b6187430c86950d1e40d402c80f5004e0bd43a8405b80b6004409f816f029a023404480a3044a004c042814702a602ac39281cd015e397c15c8125012a40d497f8118824b07340da851101ea5224305872f0e7102ae0a6808d0112028c112805b0db200440b78153005a008408c86e11f6a02ac0028068812b04fc04680850112025408d82370a09046e29a8060812b1344030405b8022053404680890146054c02d8095042205bc7d684611cbe2944057410585263e9a04ac05b002205bc0a6808d0112004c042814702a61a5404a80af05f2397a02dc01102de023400981530042016a07cc28905fd025632b824303260dbc09293d5058a19cc384405b94123d4418489f88023023407f814d0112028c112801100aa004c042814702a6008404a805b101e0afa068cf3305623d1a04ac6d9012a2eb406881b91445034618786d0812b07fc7a68eb31db6084c1068eff1e4e0a841698b9e80230234228818d0112076402a82bd01a2084c10a820d1df205e407c82ad033a041411a8dcf049e314ca56949f156e025417087b1012209b4088811b1cee3a740a380111d85046e7418f191d4e0a8412c8b62820b023402a81d9011211440c682bd01a2084c10a80f9033a004c05781d303522ce40108309168503e62288f3101f2391c12782f881f33d9c77c823b02f252b4a4f8ab705c2024473e81111d4200dc0c481470f62004476440d1811a021405f8451031a461415f40bf80aa1a7a058c0b11f960a5a058c19b0c3a087202dc05b0bfe011c0588c832aad02c605f805b0bfe02c4311801300aa03446359323044e4052068c0bf00b617fc0588623153a01540da80d1033203e405780a916f2026a07cc05b0bfe02fc167810681a30c9c06840bf880a016a058c0b102a6053448740b18c3a17542e8805b0bfe004c05881ef017e053c0a4951b2a66055c3468895023502fe009861d09e217442ea95892766243c30e814302ae1a34440826f157902c62e9818103e9)))) (q (q (ReplayFast.packedGroup 6 0x4ec1e78bcf025e026a00cc16b000e06cc08980ff036a006429a85370a72133c27f812902310066003816b022601340a181b307f62b9c0168055036a008400c811d079e04bc04d8027019e040c0ae847b012600a4056807728ba02240704019828606d4287800702d6044c0238087009a06cc1fd8ae700aa48dc1f3859d128a022c09a8019003e1a1413283c5113e024404080af295a3ef40884081800e05ac089923700aa093c0968080812305ac02a86a502da001c0d9944b0a0a41ac083401f82d602fa00cc13500aa006400f817e811705ac02a81ef03021a92043c5dd02d622d443586ab2026125c07f8700810338fc0b581530101020e38286030e020e4ca6b407d8e0a180c38086b305ed01ee26586ab047d00460088f4480f306d40b9407582560684484406f8bba21441f1800d00162c4426182da80d3182493f8069206a002c051406984b641b2033c05d0256032202bc0571c9901960d28f3c80c73e64709829d1f1901863498f9880bf063c08e923a80b73934724828f1c9501668149189043500e601c869300b100e60b7805b0072001c8cd40398072044a02dc16f00aa570202cc16f057e326406540579c960a6472b4039807201f43dd4039806e2c4401984c9036a063c02b853f04aa0f8c550800b018d00de83283df031a0f842cd8c83036500d657c831317bd000e08e802502fa010401a86930006032401b8039005a38c47bc80e31d0100d60be811d02e606d401a803700723e32020c11d09061204349852f02e500e61478253023a00940a98147029a0b040778ea70bfa1c140f28701233e188c35884e7065a07c426b82a5176900de0128f770d26120c0168e311ec6038c73f40359676076c32c805c8007000c012c25d004a37dc1478dfe80570084411402584ba0a741598f5e80330e4c00c8737022100562db880b0081004605380e480130ebc7664007828e00440018017056e144406b80590a6e14e42678007002a002401289511e2e0bc45a4942305e608b438994cd1f11009600480070006051c008801700262d2478b4009802a001c00181470022005c15b82030086054c0a6802d00123a6c01293e5246221041658ec11e4239bc77180f102f200dc150908903ee1ee405d8a4a804b13cc0a681470006004400b82b70406001c00a80091d3610c402a8f231d823c842dd80650bd6009416e87fb109e0c2c1864009802a051c0088003002e035c26785390a6e144415b820300b2010c0a684f311ee01b45a4942305e6023c01382d1045a0244a66802b1daa3ab477d806501e20022015c02b0e263aca015c5eb004a1c4c76d402580ca03d200ac0070006051c0088017056e080c0a9814d09e600547858e9f1d8a3ce47a38b4901e201942f582d101e500268a08179006e002200ac007028e00440a9801316923c2a003c0110006005c0a38153029a001c00a8f38802f010c0378427011d005602181b509e6005404780d900de080c420818a802b109c1788ecd04723a92003c003008600440a38153029a13cc1f480670bf20adc10180071d8a3b540f5801508620b7402a87fb1dae213c2dd830c802b3b141f482b70042004c918884104f20b2c46b40078006051c1f482b7040617e403381b1008600440a6802d09e6001c169801505ba0fdc00993e52462005c636809903ba3bea00bc09f1cca0304526401585a606c43fc87fd21da1f1c08f81bb01e2027a003c003028e0fa415b82030bf2019c0a984f31e8e001c21882dd00aa1fec7a4884f0b76079c186400784063d1c14c8f3d02de3d42001c011002a0b4400b8003002a001c0b78083028e054c0a684f3085601644a88091004a3b341698f38804b05ec03385f905ba1fd413e8e9f1d8a00e407887728007001c0b780031e550056003816f00063cac003816f028e3b7c0bd800702de000c041814d0022054c01684f300c600940098eb701e2005408f87a10f8a00ac02d8fe3150e02dc01a405b9fc602e401ace79228e3a22015c68f1fc609c4ad589cc804b018c0bd80070106051c0a9814d09e610ac21a805912a2024400a8e9f1d4a3ab42fc82dd221e451a00ac039154d001e0018083028e054c0a6802d09e60154003802b002a3e4478c8ea71d9e203401285c500c638c43e58068802b00ac045800700aa000c0418147029a0084279805f00c200547588ed91f52018c2e2845900d10056010802d029a051c041800300aa001c015808b00be01840a985f3002a3a5c7628ed700b600e42e284590916123c16f8ecd1cce1fa420280d301aa3b5412b81eb036d0056010814d0106000c02a80070056022c02f8061002a018c2f9817b08a21f2c22c8ab7293e3abc7458091007203c413087730f7e06f200ac4f3004200b40a6808300060154003802b0116017c03080630be6021c008815300ea00d408e8b7904e601ec00a40758be6098424781bd102a074201ac063006a2adc7328e8b0b8a01a201ac0350b7217342e285bf1d163bf47cf80d328e647f4928403580c601a47118e65006a034c16f82570f7901a601c80f122920b7a030ce9b1e463c9401c85c508b20b7c3f68855228a08d404a848301f238da02fc01105a201c202dce971dae00e42e2845906be0b7a029d55305a60b5476e402b800e01540018083029a00440a38153005a06d4279801315c63f8c0b980250562) (ReplayFast.packedGroup 6 0x3c012814700060afc02082c10022001c411801505fa0c9414782bd00120c4c5e240158022000c00782bf00820ad416085fd0c46173c3e58034801f004400a80170006001c00e91a9234e449c007800b05ca17f430085fb005a0504084953d020d00760d9805700864f9406e8182802f005400880071046000c0be801d00864f94047806b002e060c00f814d01ce07941f2807b0e02180c16b848f134d007e4118043011e01b4035817d092a1ea44a6836f0cba01fc13f80a0802f0074021808f00da01ac8a58016803b00b400180150366449c2fe860100c61a4c14381071fc2005e17e8070802b001c00b927f225204648ce925502a900460088015000e49fc8949050802b004401680071046000c00a817d003e449c2fe86010bf603bc0a380630d260a1c7f08e8304e2007200fc0071046004400a817d0366010c0a3814d011e03bc036870503ca57ac1f2807b0e02180c7cc813d0066007c23c869e803f137486c4015805a001c00a81b30086051c0a683e301de0a140f2818102c5005600391a7224e003400582e50bfa18042fd8abb03960424066801d1d0500460038823037e0afc01282c1028e053407785fd0c4617542e88075121e3be4276832d00222674009c3131759000e00a803d000e004c00182bf029a054c00f80af12de0f8c142808f0b3e17740b1875522da046200fc0130006007c6c38d6d0532355200fc015002600f400182bf00be44dc00f8007005a38c42378031010a56740be8153028e00bc0b8803f0d4a1a7c104813d0106138408c402f802a054c0018013000e0afc02f9137019200f400f802d1c6211bc018806d02fa051c0c182eb0dce00cc01b813d08f6138401740378d363edc041807c80630afc1ec817d12a6023c01881a102b500c60a9814d000e0324016803702a605340a38183057e001c032803922ba028438880308073169c46e876f05d6098c3738129027a1a6c3018fb6806f08fc0b1802f899604648b6869e803f001c0098003057e005401e884107ca48ec2cf859b02fa1c040a981188007005401e8013003e555c0018015007a007c009800712de023c55b82131cd60084057949f012e52b42f490c1028e05340178037056a3e6201bc03d2aae0854160861d0c32084c0e691a100721a1c6358dcf04da00da01cc03d2aae0b040e691a104e203141b580378db20cb45d682a316c100be30e8619039a017401c816d0d1a04f49a081d701cd007e00a803d003e25bca4f91a9011e053414081630996059200fc015000e05f400f814d0031007e00a81470042001c0098015005a38c40738822803b570c175401980f6238a00ac013004a005402481b32aae00b400c868d0066007405288c1162e034c0398171183e52e41a4813d08f6132c07e401d802606cc00a80190d1a00cc0ba8025226e0124aab85d32b3a4d44054801d05ea007c2db84cb027a02f200fc6010c320d3a00cc01300c5005601281fb0365004e0038b4b000e004c4b784028027197400391932b821a7a003c0150026006400f810b000e011c918802f0092555c1f280cb0b360164038402f805e006400a801f0216011c9188055049d00be00a801f023a042c01680550032001c023802f02fa45f457a8373002606d41f28bcf03de143a017c0492b3a555c1f291ff0195007e00c8015003e00bc0768115006e008455e40378032005400f885120ca00bc0c0818d07c203b4005801302ce4344820821a805f006400a801f10a2419400983df03de00dc013c16f02cd007e013801f004200bc19a82fe805f009c00f80af1cbd009e0b78046803f063c2648019002a410400981b504d2007c11f822f0286166c2869107041640d4034896f0682092a00fc1b50992063c1348101208246742ee829b10e20034125834106862244037826703be09aa00cc015003e001c0228018803f001c00c80150d3209d400c810b207225bc21486990cdd006600a8019000e00942ff802e8033001c0894015802a05240b58021008e001c1148055053e00ec00f8019004d00ee010802d003e261a013ca0d1426282c0608a15249e1c7418287a706363f2491489e2803f007c076801502d6011c181802d01fe009c1be803b146e24b43ee8fc326c228b201dc16b01fe00b400a8047003e03b40138303077200ec9fa8fc305161f7452289af02420c9c4f8403b86fa0d42013c303131e26544cb837f1fbd007e00a802102d6011c181802d01fe015400f898f004e06044ca863d1fbd009e1158a4e803f00b400380150292034c010816b008e0c0c07f805506fa007c0cb80271d0e03ac6e8402786fa0c0c0b580ff036a060414180270a1e1b849278fdf1735009e0b58107030208a4268803b0366044c1fd869f0cd21a142de8e510b3a009c07b80a507cd00ee26784d10a6a05ac114861b0c421a342db82a7020e031417a861f015e009c1e88b78803f28dc1be892d0fba3f0c9b085b280330b9c0c0816b0d4a1a8430d8240802b00643108071003205ac003861700aa011c01d81af0c3601e4293801506cd0066003816b01fe01540da81b3022600640aa81330a02142400f8077009a0f540278221110651740278049001a046436c90f70daa067c16285ad025a0d0422786ad02da397a03bc16b0366142408985dd023101360b5804707cd007e0b58007036614045738113036a)) (q (ReplayFast.packedGroup 5 0x275c26080b3103e114c7cc4005800203b4016800705062602000c0010009001e0168021130d00160168021130e008450a802100161b9c88d8a0a8003008400381cd00a2000c0b58007000207340d0808d0c420014089827b0012087487481c1106202c2004c00302d6001c000800504f618840468113039a00246084007805a000c005816b000e00340468621000a044c014830306420c9c007801104020cbc1ae886f13c10046007870500260d84008401386462f5c4588bc08023193c0e783a101be2b243ee400f90fa08044cb400d851600b44be828b1362000c010800b051601c4028828302d6266c3e48393255e26740e48185116d002e003802a800b000c0b582228007000c00380050d2a019c00180050216003c8d3800d005a002c067922b23525642007c00f002a000c002802100221a54085813902a6051c028824f191e004c4bd82e8802b01c4008c003000a1a54085800f04260044057801a80230014007820d0426076400380032b821a3c34a86990c22042c11a824f156e07e400882111f1a3c0c3f28f2a80233a340258e6f0c4a094c18a400f800e000c00295c10d3209d2002c0070006042c002919b16220112002c003000a05bc0078f8c800b001406580070006042c02183e30bba07940134005805a000c0c080ed000a034c0618e92801f04147bb4009a0564792001c0030012054c01180030012054c6384009804200240078011000e57048cd80288023004400b81b30032051c00380151045006600780170366010c00c817d000e07941f280190012005c0d98085000605f400387050246045c32e8649001e11b402183d9023a254c019801d2be653bc086829100f616dc30186a3003e0b240a38786803f04f4270401d8032002400b817d000e0074a09915d0c16086200ec0190012005c0d98085000605f400387050246045c32e81c7029a01ea00cc00f002e06cc02180110012000c1f185dd02a2436415a8160802f000c004800f003a48c4820802d040e005c00c828725460754346801f1a3e3fec58e401fa1d2041c7f09318803b000c00d801700331a4c03140178022003c00388232352080c0be8147029a006400ac0e901dd004600780090006005402b8213229a004200ace4d1c960a746de4011801e002400388230006085c10c91a9040605f40a3814d0032083c725400f8012001c00181bf057e0094109805b00060afc074806100350026003800f037e003c00880071046000c15f80250082051c004805b025a004c00a82fd064a0b6422d805315b1004e30082450c4500260078025029a0b0415f80090c02188c2e88075121e13b4009832c8013) (q (ReplayFast.packedGroup 2 0x65453c4007801615ac0028003000205dc0c081f302d6078c076817d13ba28a451b93d3071e1eac50187810e1619a447e8a32800b00040028007001615ac0ac871f000605dc0c081f301da05f40108a09139e28349e984c10f5e1484505400780160014001800102ee06040f9816b01da05f4141836113a6) (ReplayFast.packedGroup 0 0x5a000c010816b000203b40f18005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34868 : (runProg 6 (evenMask 217) (s34868,get4 s34868 0) p34868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s34868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R (R Z5133 u14 14) u78 78),Z1009,Z1009⟩,⟨(R Z1812 u103 103),(R Z5789 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3879,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5240,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1972,Z6108,Z1972,Z1972⟩,⟨Z2828,(R (R Z7138 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),Z4272,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,Z5389,Z1412,Z1412⟩,⟨Z2230,Z6418,Z2230,Z2230⟩,⟨(R Z3046 u124 124),(R (R Z7550 u44 44) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5059 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5540,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6624,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3335,(R Z7775 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1844 u44 44),Z5976,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2673 120),Z6909,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z247,(R (R Z4135 u14 14) u78 78),Z247,Z247⟩,⟨Z1321,(R Z5291 u103 103),Z1321,Z1321⟩,⟨Z2031,Z6150,Z2031,Z2031⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7249,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z537 u12 12),Z4330,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1447 76),Z5426,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2312 45),(R (R Z6508 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7612 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z927,(R (R Z5077 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5590 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3428,(R (R Z7819 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5185 u14 14) u78 78),Z1127,Z1127⟩,⟨(R Z1870 u108 108),Z6012,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2757 u56 56),Z6986,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4154 u14 14) u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1352,(R Z5332 u103 103),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z6260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2961 60),(R (R Z7325 u44 44) u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z564,(R Z4392 u103 103),Z564,Z564⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6550,Z2329,Z2329⟩,⟨Z3209,Z7707,Z3209,Z3209⟩⟩,⟨⟨Z968,(R (R Z5095 u14 14) u78 78),Z968,Z968⟩,⟨Z1723,Z5652,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6729,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨Z1943,Z6066,Z1943,Z1943⟩,⟨Z2778,Z7025,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4183 u14 14) u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1388,Z5362,Z1388,Z1388⟩,⟨Z2179,(R (R Z6376 u44 44) u108 108),Z2179,Z2179⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨Z724,(R Z4558 u103 103),Z724,Z724⟩,⟨(R u29 Z1504 29),(R Z5513 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),Z6586,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u120 Z3298 120),Z7738,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z993,(R (R Z5115 u14 14) u78 78),Z993,Z993⟩,⟨Z1760,Z5718,Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5139 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1817 u103 103),(R Z5827 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6860,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3884,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5256,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨(R u120 Z2868 120),(R (R Z7152 u44 44) u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4284 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 Z1420 60),Z5401,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨(R Z3050 u124 124),Z7580,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z904,(R (R Z5063 u14 14) u78 78),Z904,Z904⟩,⟨(R u29 Z1569 29),(R Z5559 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2470 80),(R (R Z6632 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3352,(R (R Z7779 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u93 Z1076 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5988,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4139 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1330,Z5312,Z1330,Z1330⟩,⟨(R u8 Z2037 8),Z6164,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2916,Z7269,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z543 76),Z4336,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1456 76),Z5433,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7616 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,(R (R Z5081 u14 14) u78 78),Z931,Z931⟩,⟨(R u80 Z1648 80),Z5599,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R Z7823 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5194,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6024,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),(R (R Z6994 u44 44) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z340,(R (R (R Z4160 u14 14) u78 78) u103 103),Z340,Z340⟩,⟨Z1356,Z5340,Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6280,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,Z7354,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4422,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1491 93),Z5463,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6560,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),(R (R Z7713 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z979,(R (R Z5101 u14 14) u78 78),Z979,Z979⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6737,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3833,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z5221,Z1191,Z1191⟩,⟨Z1953,(R (R Z6074 u44 44) u108 108),Z1953,Z1953⟩,⟨Z2787,Z7082,Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4188 u14 14) u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1396,Z5371,Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z6384,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3006 60),Z7498,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4588,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z5521,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z6596,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3305 120),Z7745,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z997,(R (R (R Z5119 u14 14) u78 78) u103 103),Z997,Z997⟩,⟨Z1765,(R Z5727 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6812,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R (R Z5143 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1822,Z5935,Z1822,Z1822⟩,⟨Z2628,(R (R Z6867 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z194,(R (R Z4123 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1989,Z6132,Z1989,Z1989⟩,⟨(R u120 Z2874 120),(R (R Z7156 u44 44) u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4308,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1428 60),Z5410,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2239 u108 108),Z6434,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3061 60),Z7586,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z908,(R (R Z5067 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1583 93),(R Z5565 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2481 80),(R (R Z6644 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3392,(R (R Z7798 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z5996,Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z6957,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4144 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,Z5316,Z1342,Z1342⟩,⟨(R u8 Z2048 8),Z6196,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2933 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4362,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1471 29),Z5438,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z6532 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z7689,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z936,(R (R Z5087 u14 14) u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6696,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨(R Z1145 u88 88),Z5198,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨Z2770,Z7013,Z2770,Z2770⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4165 u14 14) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,Z5345,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6352,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z7374,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z605 76),Z4476,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1495 93),Z5472,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6570,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z984,(R (R Z5105 u14 14) u78 78),Z984,Z984⟩,⟨Z1751,Z5692,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z6747 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),Z5225,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z6082,Z1960,Z1960⟩,⟨(R Z2808 u56 56),Z7101,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4200,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z5375,Z1403,Z1403⟩,⟨(R Z2188 u108 108),Z6396,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z7517,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4648 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z6606,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,(R (R Z7750 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5125 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1787,Z5737,Z1787,Z1787⟩,⟨(R u49 Z2587 49),(R (R Z6832 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1830,Z5960,Z1830,Z1830⟩,⟨(R u120 Z2661 120),Z6893,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4130 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z5285 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1999,(R (R Z6142 u44 44) u108 108),Z1999,Z1999⟩,⟨(R u120 Z2883 120),(R (R Z7208 u44 44) u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4318,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1441,Z5421,Z1441,Z1441⟩,⟨(R u45 Z2298 45),(R Z6448 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7605 u44 44) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z923,(R (R Z5073 u14 14) u78 78),Z923,Z923⟩,⟨(R u93 Z1593 93),Z5580,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),(R (R Z5177 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1866 u108 108),(R (R Z6004 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2743,Z6966,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4148 u14 14) u78 78),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1348,Z5326,Z1348,Z1348⟩,⟨(R u120 Z2070 120),Z6224,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2946,(R Z7291 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z555,Z4380,Z555,Z555⟩,⟨(R u29 Z1483 29),Z5447,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6540,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,(R (R Z7698 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z959,(R (R Z5091 u14 14) u78 78),Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6720,Z2522,Z2522⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),Z5206,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,Z6052,Z1936,Z1936⟩,⟨(R u120 Z2774 120),(R (R Z7017 u44 44) u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4170 u14 14) u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1377,Z5354,Z1377,Z1377⟩,⟨(R Z2157 u44 44),Z6364,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2995 u124 124),(R (R Z7379 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4534,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5481 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z6578,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7731 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z989,(R (R Z5109 u14 14) u78 78),Z989,Z989⟩,⟨Z1755,Z5708,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),Z5233,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1967,Z6092,Z1967,Z1967⟩,⟨(R u120 Z2817 120),(R (R Z7121 u44 44) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5382 u103 103),Z1408,Z1408⟩,⟨(R Z2211 u44 44),Z6410,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3042,(R (R Z7539 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5534 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6616,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,(R (R Z7769 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z1005,(R (R Z5129 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1799,(R Z5762 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z6845,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1017,(R (R Z5136 u14 14) u78 78),Z1017,Z1017⟩,⟨(R Z1813 u103 103),(R Z5790 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6854,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3880,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5245,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨Z2831,(R (R Z7145 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z488 76),Z4276,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1413,(R Z5391 u103 103),Z1413,Z1413⟩,⟨Z2231,Z6420,Z2231,Z2231⟩,⟨(R Z3047 u124 124),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5060 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5541,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6626 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,(R (R Z7776 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z5158 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R Z2678 u124 124),(R (R Z6910 u44 44) u108 108),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4136 u14 14) u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1322,Z5296,Z1322,Z1322⟩,⟨Z2032,Z6154,Z2032,Z2032⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7250 u44 44) u108 108),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4331,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1450,Z5430,Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z6510,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7613 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z928,(R (R Z5078 u14 14) u78 78),Z928,Z928⟩,⟨(R u80 Z1638 80),Z5591,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3430,(R (R Z7820 u44 44) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R (R Z5186 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R Z2758 u56 56),Z6987,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4155 u14 14) u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1353,Z5334,Z1353,Z1353⟩,⟨(R u45 Z2089 45),Z6264,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2962 60),Z7345,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4404,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1488 93),Z5457,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6552,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7708,Z3211,Z3211⟩⟩,⟨⟨Z969,(R (R Z5096 u14 14) u78 78),Z969,Z969⟩,⟨Z1725,Z5653,Z1725,Z1725⟩,⟨(R u49 Z2527 49),(R Z6730 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨Z1946,Z6068,Z1946,Z1946⟩,⟨Z2779,(R Z7026 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4184 u14 14) u78 78),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1390,Z5363,Z1390,Z1390⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,⟨(R u60 Z3000 60),(R (R Z7494 u44 44) u108 108),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4560 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5514,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6588,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3299 120),(R (R Z7741 u44 44) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5116 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨Z2574,Z6807,Z2574,Z2574⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1024,Z1024⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6861,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3885,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5257,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1983,Z6126,Z1983,Z1983⟩,⟨(R u120 Z2869 120),(R (R Z7153 u44 44) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4288,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u60 Z1422 60),Z5402,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2236 u108 108),Z6428,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3051,(R (R Z7581 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z905,(R (R Z5064 u14 14) u78 78),Z905,Z905⟩,⟨(R u93 Z1580 93),(R Z5560 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),(R (R Z6634 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3355,(R (R Z7780 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z5990,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z6927,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4140 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1335,Z5313,Z1335,Z1335⟩,⟨(R u8 Z2039 8),(R Z6168 u64 64),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2921 113),(R Z7271 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4338 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1461 u124 124),Z5434,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,(R (R Z5082 u14 14) u78 78),Z932,Z932⟩,⟨(R u80 Z1651 80),(R Z5600 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R (R Z7825 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z5195,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6026 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),(R (R Z7002 u44 44) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z343,(R (R Z4162 u14 14) u78 78),Z343,Z343⟩,⟨Z1357,Z5341,Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z6286,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,(R (R Z7355 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z599 76),Z4427,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1492 93),Z5464,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z6564,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,(R (R Z7714 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z980,(R (R Z5102 u14 14) u78 78),Z980,Z980⟩,⟨Z1737,Z5658,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6740,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z5222,Z1193,Z1193⟩,⟨Z1954,(R (R Z6076 u44 44) u108 108),Z1954,Z1954⟩,⟨Z2801,(R (R Z7088 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4192,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1400,Z5372,Z1400,Z1400⟩,⟨(R Z2185 u108 108),Z6386,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3009 60),(R Z7500 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4592 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),Z5522,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z6600 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u120 Z3310 120),Z7746,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z998,(R (R Z5120 u14 14) u78 78),Z998,Z998⟩,⟨Z1770,(R Z5730 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2578 49),Z6815,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R (R Z5146 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1824,Z5954,Z1824,Z1824⟩,⟨(R u60 Z2648 60),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4124 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5267,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1994,Z6134,Z1994,Z1994⟩,⟨(R u120 Z2877 120),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z512,Z4309,Z512,Z512⟩,⟨(R u60 Z1431 60),Z5411,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2240 u108 108),Z6436,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3067 60),(R Z7587 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z920,(R (R Z5068 u14 14) u78 78),Z920,Z920⟩,⟨(R u93 Z1590 93),Z5571,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),(R (R Z6646 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3395,(R (R Z7799 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1091,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1091,Z1091⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨Z2731,(R Z6958 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4145 u14 14) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1344,Z5317,Z1344,Z1344⟩,⟨(R Z2051 u56 56),Z6204,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2934 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4366,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1472 29),Z5441,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),Z6534,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R (R Z7690 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z941,(R (R Z5088 u14 14) u78 78),Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5610,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6708 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,(R (R Z7830 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1146,Z5199,Z1146,Z1146⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u120 Z2771 120),Z7014,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4166 u14 14) u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,Z5347,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6358,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,(R Z7376 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4492,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5473 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6572,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3259,(R Z7722 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z985,(R (R Z5106 u14 14) u78 78),Z985,Z985⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6756,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R Z5227 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨(R Z2809 u56 56),(R Z7106 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4234,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,Z5376,Z1404,Z1404⟩,⟨Z2189,(R Z6398 u64 64),Z2189,Z2189⟩,⟨Z3037,Z7520,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4668,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1535 93),Z5531,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6608,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,(R (R Z7751 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5126 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1788,Z5742,Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z6833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1831,Z5964,Z1831,Z1831⟩,⟨(R u120 Z2666 120),(R (R Z6894 u44 44) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4131 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5286 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2001,(R (R Z6144 u44 44) u108 108),Z2001,Z2001⟩,⟨(R u120 Z2887 120),(R (R Z7220 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z534 u12 12),Z4322,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1442 76),Z5422,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2299 45),Z6496,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7606,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z924,(R (R Z5074 u14 14) u78 78),Z924,Z924⟩,⟨(R u93 Z1594 93),Z5586,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6654,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,(R Z7814 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),(R (R Z5178 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1867,Z6006,Z1867,Z1867⟩,⟨Z2753,Z6982,Z2753,Z2753⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4150 u14 14) u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1349,Z5328,Z1349,Z1349⟩,⟨(R u120 Z2073 120),Z6244,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2950 60),(R (R Z7313 u44 44) u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z556,Z4382,Z556,Z556⟩,⟨(R u93 Z1484 93),Z5448,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R Z7704 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z960,(R (R Z5092 u14 14) u78 78),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6723,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),Z5207,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,Z6060,Z1937,Z1937⟩,⟨(R u120 Z2775 120),(R (R Z7019 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4171 u14 14) u78 78),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1380,(R Z5355 u103 103),Z1380,Z1380⟩,⟨(R Z2159 u44 44),Z6366,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2996 u124 124),(R (R Z7380 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4536,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R Z5483 u103 103),Z1500,Z1500⟩,⟨(R Z2381 u78 78),Z6580,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u120 Z3292 120),(R Z7732 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5110 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1756,(R Z5709 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),Z5234,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,Z6096,Z1968,Z1968⟩,⟨(R u120 Z2818 120),Z7126,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z455,Z4258,Z455,Z455⟩,⟨Z1409,Z5383,Z1409,Z1409⟩,⟨(R Z2212 u44 44),Z6412,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3043,(R (R Z7546 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6617,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,Z7770,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1800,(R Z5766 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6846,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R (R Z5137 u14 14) u78 78),Z1018,Z1018⟩,⟨(R Z1814 u103 103),(R Z5795 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3881,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1212 24),Z5246,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1974,Z6116,Z1974,Z1974⟩,⟨(R Z2839 u103 103),Z7146,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4280,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1414,(R Z5392 u103 103),Z1414,Z1414⟩,⟨Z2232,(R (R Z6422 u44 44) u108 108),Z2232,Z2232⟩,⟨(R Z3048 u124 124),(R Z7556 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z883,(R (R Z5061 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z5543 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6628 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3341,(R (R Z7777 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5980,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6912,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,(R (R Z4137 u14 14) u78 78),Z283,Z283⟩,⟨Z1323,Z5297,Z1323,Z1323⟩,⟨(R u8 Z2034 8),Z6156,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7258 u44 44) u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4332,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1451 76),Z5431,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2314 109),Z6512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7614 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z929,(R (R Z5079 u14 14) u78 78),Z929,Z929⟩,⟨(R u80 Z1642 80),Z5593,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2511 113),Z6666,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R (R Z7821 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R Z5192 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z6020,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2760 u56 56),Z6990,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z318,(R (R Z4156 u14 14) u78 78),Z318,Z318⟩,⟨Z1354,Z5335,Z1354,Z1354⟩,⟨(R u45 Z2095 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2965,(R (R Z7346 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z593 76),Z4416,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),Z7709,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,(R (R Z5097 u14 14) u78 78),Z970,Z970⟩,⟨Z1733,Z5654,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6734,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,(R Z5214 u103 103),Z1187,Z1187⟩,⟨Z1948,Z6070,Z1948,Z1948⟩,⟨Z2780,(R (R Z7046 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4186 u14 14) u78 78),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1394,Z5366,Z1394,Z1394⟩,⟨Z2182,Z6380,Z2182,Z2182⟩,⟨(R u60 Z3004 60),Z7495,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),Z5516,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6592,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3300,Z7742,Z3300,Z3300⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5117 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1762,Z5724,Z1762,Z1762⟩,⟨Z2575,Z6810,Z2575,Z2575⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5141 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1819,Z5883,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z6862 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3886,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5260 u103 103),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1984,Z6128,Z1984,Z1984⟩,⟨(R u120 Z2871 120),(R (R Z7154 u44 44) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4294,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1424,Z5403,Z1424,Z1424⟩,⟨(R Z2237 u108 108),Z6430,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3054 60),Z7582,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z906,(R (R (R Z5065 u14 14) u78 78) u103 103),Z906,Z906⟩,⟨(R u93 Z1581 93),(R Z5561 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),(R (R Z6636 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3357,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5992,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4142 u14 14) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,Z5314,Z1337,Z1337⟩,⟨(R u8 Z2043 8),Z6180,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2927 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4340 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1468 29),(R Z5435 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6526,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R Z7622 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z933,(R (R Z5083 u14 14) u78 78),Z933,Z933⟩,⟨(R Z1654 u88 88),Z5601,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),(R Z6688 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z5196,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),(R Z6028 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R (R Z7009 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4163 u14 14) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,Z5342,Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6288,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,(R (R Z7363 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4444,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5465 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6566 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,(R (R Z7715 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z981,(R (R Z5103 u14 14) u78 78),Z981,Z981⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),Z5223,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,Z6078,Z1956,Z1956⟩,⟨Z2804,Z7098,Z2804,Z2804⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4194,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1401,Z5373,Z1401,Z1401⟩,⟨(R Z2186 u108 108),Z6388,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3015,(R (R Z7515 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z759 80),(R Z4624 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1530 93),(R Z5524 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2396 45),(R (R Z6602 u44 44) u108 108),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3313 u124 124),(R (R Z7748 u44 44) u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z999,(R (R Z5121 u14 14) u78 78),Z999,Z999⟩,⟨Z1772,(R Z5731 u103 103),Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1035,(R (R Z5147 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1825,Z5956,Z1825,Z1825⟩,⟨(R Z2651 u56 56),(R Z6873 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4126 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z5269 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z6136,Z1996,Z1996⟩,⟨(R u120 Z2878 120),(R Z7169 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z530,Z4314,Z530,Z530⟩,⟨(R Z1434 u12 12),Z5417,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2241,Z6440,Z2241,Z2241⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7590 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z921,(R (R Z5071 u14 14) u78 78),Z921,Z921⟩,⟨(R u93 Z1591 93),Z5576,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,(R (R Z7800 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1095,Z1095⟩,⟨Z1863,Z6000,Z1863,Z1863⟩,⟨Z2734,Z6963,Z2734,Z2734⟩⟩,⟨⟨Z300,(R (R Z4146 u14 14) u78 78),Z300,Z300⟩,⟨Z1346,(R Z5319 u103 103),Z1346,Z1346⟩,⟨Z2067,(R (R Z6208 u44 44) u108 108),Z2067,Z2067⟩,⟨(R u113 Z2939 113),(R (R Z7276 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,Z4370,Z551,Z551⟩,⟨(R u29 Z1475 29),Z5443,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),Z6536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),Z7692,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z957,(R (R Z5089 u14 14) u78 78),Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5625 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6712 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),(R Z5200 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1930,Z6048,Z1930,Z1930⟩,⟨(R u120 Z2772 120),(R Z7015 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4167 u14 14) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,Z5350,Z1369,Z1369⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨(R Z2993 u124 124),(R (R Z7377 u44 44) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4512,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1497 93),Z5476,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,Z7727,Z3260,Z3260⟩⟩,⟨⟨Z986,(R (R (R Z5107 u14 14) u78 78) u103 103),Z986,Z986⟩,⟨Z1753,Z5701,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),Z5229,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z6086,Z1963,Z1963⟩,⟨(R Z2810 u56 56),Z7119,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5380,Z1406,Z1406⟩,⟨Z2209,Z6406,Z2209,Z2209⟩,⟨Z3038,(R (R Z7524 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4692,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1552 u78 78),Z5532,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2411 109),Z6612,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R (R Z7752 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z1003,(R (R Z5127 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1789,Z5746,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6840,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,(R (R Z5155 u14 14) u78 78),Z1039,Z1039⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨(R u120 Z2667 120),Z6899,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4132 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R Z5287 u103 103),Z1304,Z1304⟩,⟨Z2002,Z6146,Z2002,Z2002⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7240,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z535 u12 12),Z4326,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1444,(R Z5423 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2303 45),Z6500,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,Z7609,Z3105,Z3105⟩⟩,⟨⟨Z925,(R (R Z5075 u14 14) u78 78),Z925,Z925⟩,⟨(R u93 Z1595 93),Z5588,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,Z7815,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),(R (R Z5181 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1868 u108 108),Z6008,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2754,Z6984,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4151 u14 14) u78 78),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1350,Z5329,Z1350,Z1350⟩,⟨(R (R Z2078 u72 72) u103 103),Z6252,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z2958 60),Z7315,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z557,Z4384,Z557,Z557⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R (R Z7705 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z962,(R (R Z5093 u14 14) u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5645,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1157 24),Z5208,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1940,Z6062,Z1940,Z1940⟩,⟨(R u120 Z2776 120),(R (R Z7020 u44 44) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4172 u14 14) u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1382,Z5357,Z1382,Z1382⟩,⟨Z2170,Z6368,Z2170,Z2170⟩,⟨Z2997,(R (R Z7381 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4551,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6582,Z2382,Z2382⟩,⟨Z3293,Z7733,Z3293,Z3293⟩⟩,⟨⟨Z991,(R (R Z5113 u14 14) u78 78),Z991,Z991⟩,⟨Z1758,Z5716,Z1758,Z1758⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5236,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1969,(R Z6100 u64 64),Z1969,Z1969⟩,⟨(R u120 Z2820 120),Z7129,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,Z4260,Z459,Z459⟩,⟨Z1410,Z5384,Z1410,Z1410⟩,⟨(R Z2214 u44 44),Z6414,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3044,(R (R Z7547 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5057 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6619,Z2435,Z2435⟩,⟨Z3331,Z7773,Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5131 u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1801,(R Z5767 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2603 113),Z6848,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1019,(R (R Z5138 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3883,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5250 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R u120 Z2867 120),(R Z7151 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z495,(R Z4281 u103 103),Z495,Z495⟩,⟨(R u60 Z1417 60),Z5398,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2233,(R (R Z6424 u44 44) u108 108),Z2233,Z2233⟩,⟨(R Z3049 u124 124),(R Z7565 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z894,(R (R Z5062 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1568 29),Z5550,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6630 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3351,(R (R Z7778 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R u49 Z2693 49),Z6924,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z292,(R (R Z4138 u14 14) u78 78),Z292,Z292⟩,⟨Z1327,Z5302,Z1327,Z1327⟩,⟨Z2035,Z6160,Z2035,Z2035⟩,⟨(R u49 Z2895 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z542 76),Z4334,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1453 76),Z5432,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2315 109),Z6516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7615 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z930,(R (R (R Z5080 u14 14) u78 78) u103 103),Z930,Z930⟩,⟨(R u80 Z1644 80),Z5598,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),Z6674,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5193,Z1139,Z1139⟩,⟨Z1894,Z6022,Z1894,Z1894⟩,⟨(R u120 Z2762 120),Z6993,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z320,(R (R (R Z4159 u14 14) u78 78) u103 103),Z320,Z320⟩,⟨Z1355,Z5339,Z1355,Z1355⟩,⟨(R u45 Z2096 45),Z6272,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2978,Z7351,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4418,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6556,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),(R (R Z7712 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z971,(R (R Z5100 u14 14) u78 78),Z971,Z971⟩,⟨Z1735,(R Z5655 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6735,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z5217,Z1190,Z1190⟩,⟨Z1951,Z6072,Z1951,Z1951⟩,⟨Z2785,(R (R Z7061 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4187 u14 14) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6382,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3005 60),Z7496,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4586,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5520,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z6594,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u120 Z3304 120),Z7743,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5118 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1763,(R Z5725 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,(R (R Z5142 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1821,Z5902,Z1821,Z1821⟩,⟨Z2626,(R (R Z6863 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4122 u14 14) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,Z6130,Z1987,Z1987⟩,⟨(R u120 Z2872 120),(R (R Z7155 u44 44) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨(R u60 Z1426 60),Z5407,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2238 u108 108),Z6432,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3056 60),Z7585,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z907,(R (R Z5066 u14 14) u78 78),Z907,Z907⟩,⟨(R u93 Z1582 93),(R Z5564 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2477 80),(R (R Z6640 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3359,(R (R Z7797 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5994,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6954,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4143 u14 14) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1341,Z5315,Z1341,Z1341⟩,⟨(R u8 Z2045 8),Z6192,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2928 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4350,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1469 29),Z5436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6528,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),(R Z7629 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z934,(R (R Z5086 u14 14) u78 78),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6692,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,(R (R Z7828 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z5197,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1920 u103 103),Z6030,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z7011,Z2769,Z2769⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4164 u14 14) u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,Z5343,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6350,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,(R (R Z7370 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4464,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1494 93),Z5471,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R Z6568 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3244,(R (R Z7716 u44 44) u108 108),Z3244,Z3244⟩⟩,⟨⟨Z983,(R (R Z5104 u14 14) u78 78),Z983,Z983⟩,⟨Z1750,(R Z5664 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),Z5224,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨Z2807,(R (R Z7100 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1402,(R Z5374 u103 103),Z1402,Z1402⟩,⟨Z2187,Z6392,Z2187,Z2187⟩,⟨Z3016,Z7516,Z3016,Z3016⟩⟩,⟨⟨Z776,(R Z4644 u103 103),Z776,Z776⟩,⟨(R u93 Z1531 93),Z5526,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R (R Z6604 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3317,(R (R Z7749 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5122 u14 14) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1786,Z5736,Z1786,Z1786⟩,⟨(R u49 Z2586 49),Z6831,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R (R Z5148 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨(R u120 Z2660 120),Z6890,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4128 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z5280,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,Z6138,Z1998,Z1998⟩,⟨(R u120 Z2880 120),(R (R Z7181 u44 44) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨Z1440,Z5420,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6444,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7598 u44 44) u108 108),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z922,(R (R Z5072 u14 14) u78 78),Z922,Z922⟩,⟨(R u93 Z1592 93),Z5579,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3413,(R (R Z7801 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1096 24),(R (R Z5176 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1865 u108 108),(R (R Z6002 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2742,(R (R Z6964 u44 44) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4147 u14 14) u78 78),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1347,Z5321,Z1347,Z1347⟩,⟨(R u120 Z2068 120),Z6216,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2942,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z554,Z4374,Z554,Z554⟩,⟨(R u29 Z1476 29),(R Z5446 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z6538,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,(R Z7696 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z958,(R (R Z5090 u14 14) u78 78),Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6713,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5203,Z1148,Z1148⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u120 Z2773 120),(R (R Z7016 u44 44) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4168 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,Z5353,Z1370,Z1370⟩,⟨Z2156,Z6362,Z2156,Z2156⟩,⟨(R Z2994 u124 124),(R (R Z7378 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R u93 Z1498 93),Z5479,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,Z7730,Z3261,Z3261⟩⟩,⟨⟨Z988,(R (R Z5108 u14 14) u78 78),Z988,Z988⟩,⟨Z1754,Z5707,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨Z1966,Z6088,Z1966,Z1966⟩,⟨(R u120 Z2815 120),Z7120,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5381,Z1407,Z1407⟩,⟨(R Z2210 u44 44),Z6408,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3041,(R (R Z7532 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4704,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1553,Z5533,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6614,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3323,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z1004,(R (R Z5128 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1791,(R Z5753 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2590 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),(R (R Z5156 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨Z2670,(R Z6900 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z244,(R (R Z4134 u14 14) u78 78),Z244,Z244⟩,⟨Z1307,(R Z5290 u103 103),Z1307,Z1307⟩,⟨Z2030,Z6148,Z2030,Z2030⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7241 u44 44) u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4328,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1445 76),Z5425,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2306 45),(R (R Z6506 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7611 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,(R (R Z5076 u14 14) u78 78),Z926,Z926⟩,⟨Z1606,Z5589,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,(R (R Z7818 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5182 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1869 u108 108),Z6010,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2755 u56 56),(R (R Z6985 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4152 u14 14) u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1351,Z5330,Z1351,Z1351⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨(R u60 Z2959 60),Z7318,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,Z4388,Z558,Z558⟩,⟨(R u93 Z1486 93),Z5453,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6548,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,Z7706,Z3208,Z3208⟩⟩,⟨⟨Z967,(R (R (R Z5094 u14 14) u78 78) u103 103),Z967,Z967⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6728,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),Z5210,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1941,Z6064,Z1941,Z1941⟩,⟨Z2777,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4182 u14 14) u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1383,Z5358,Z1383,Z1383⟩,⟨Z2171,(R (R Z6374 u44 44) u108 108),Z2171,Z2171⟩,⟨(R Z2998 u124 124),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4554,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5502,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6584,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3294,(R (R Z7734 u44 44) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z992,(R (R Z5114 u14 14) u78 78),Z992,Z992⟩,⟨Z1759,(R Z5717 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u24 Z1206 24),(R Z5239 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1971,Z6102,Z1971,Z1971⟩,⟨(R u120 Z2822 120),(R (R Z7130 u44 44) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4266,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1411,Z5388,Z1411,Z1411⟩,⟨Z2229,Z6416,Z2229,Z2229⟩,⟨Z3045,(R (R Z7549 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5058 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5537,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6620,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3333,Z7774,Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z5132 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1811,Z5772,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34868 ok34868)
