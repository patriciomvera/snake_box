import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s37341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 6789149499130388987926) (lf 57349)) (node (lf 15100797073) (lf 1008923975214694486) (lf 15100797073) (lf 15100797073)) (node (lf 12953559197) (lf 123156577386536) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 1044920335768289302) (lf 17248821457) (lf 17248821457))) (node (node (lf 40134926016521) (lf 774698305241579536) (lf 1044936275599605816) (lf 40134926016521)) (node (lf 57727112241161) (lf 98965710602256) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 936856485035114564) (lf 15638257865) (lf 15638257865))) (node (node (lf 81604190059559036492267526) (lf 1134996726899245086) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071961176664260774) (lf 7896026204447548293148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122059750981774) (lf 112163608428616) (lf 122059750981774) (lf 122059750981774)) (node (lf 16309182643) (lf 5239505895649074839560) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 900827139937992756) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 9298059819944828796958) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 1130504670935449612) (lf 6510272597) (lf 6510272597)) (node (lf 3187075) (lf 7674593209172499939340) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8707610890496253411364) (lf 1335435)) (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 7084369473998944649260) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515))) (node (node (lf 13490004101) (lf 963859940119330832) (lf 1071964470836248644) (lf 13490004101)) (node (lf 128104447402121) (lf 7822338300747308433424) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 7896107282434980642868) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484331) (lf 127553751547974) (lf 16980484331) (lf 16980484331))) (node (node (lf 6420178585566483398790) (lf 900827139132686376) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369129474180055056) (lf 7896125283639350624284) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 14027432081) (lf 138552156323916) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513980628) (lf 6789140484234552836104) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429708439) (lf 900825483422752832) (lf 14429708439) (lf 14429708439)) (node (lf 3825655849) (lf 7527046293573482151976) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 140754333827084) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 936825693676290060) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9002947946860493013028) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 86871082516496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 91269867552806) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 783715955829489692) (lf 1107999865461932102) (lf 15944059559947)) (node (lf 15772016811) (lf 7526983236581629083676) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 1648378493627318318) (lf 1071971070926241872) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14026940559) (lf 900827139401121836) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864341) (lf 7895963155152276619294) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 747682759421771784) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 1153022668803866632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416360585) (lf 918844288233209928) (lf 12416360585) (lf 12416360585)) (node (lf 499763) (lf 7084360464600666636328) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1071941932995690510) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 7674584203072756809742) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 936839987327451174) (lf 1543626759)) (node (lf 127005875298439) (lf 7379472327789397770256) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 8264952088618760306734) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 138001057890360) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 10469531676) (lf 1153056760107286632) (lf 112709673787525)) (node (lf 1062952877763674252) (lf 7379472334386467536924) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301325) (lf 7896125303430559924288) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906709713) (lf 1130534364192292972) (lf 15906709713) (lf 15906709713))) (node (node (lf 46731190509573) (lf 900815587817930787) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 95668115193886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1098963530357309448) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347548) (lf 7674485122781442850828) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572181645) (lf 1008918479804039244) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 7527172394363048755240) (lf 1400987) (lf 1400987)) (node (lf 9298167940976408625308) (lf 1044920335634071572) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3178801) (lf 8560036929110215540756) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 8560117995003019984918) (lf 155655)) (node (lf 12953297041) (lf 14362632278) (lf 12953297041) (lf 12953297041)) (node (lf 16980091061) (lf 7379481350381815316524) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 1130537656955863062) (lf 827459) (lf 827459))) (node (node (lf 9740205152082650513412) (lf 819744752043212816) (lf 8707800052675719594040) (lf 9740205152082650513412)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 117659421818926) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 1062957274601717828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154485289) (lf 7527136358968959959068) (lf 3154485289) (lf 3154485289)) (node (lf 130856783528078) (lf 9298122893429356281928) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727329415253) (lf 630578719320277000) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7822230220957683957892) (lf 1135006073083625524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 8265060166213724373022) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 137998105100300) (lf 794711) (lf 794711)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 828752496087728164) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 7822122127965194256400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 9297978762848117375020) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 1008913528579162128) (lf 8707800059272789360708) (lf 110512261177481)) (node (lf 128105521160329) (lf 7896161305839299887120) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 7896125296833490157620) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 130852286480454) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973577) (lf 1008898686447255592) (lf 1140973577) (lf 1140973577)) (node (lf 12282405043) (lf 9298113862040845713436) (lf 12282405043) (lf 12282405043)) (node (lf 1843409) (lf 123159530176596) (lf 1843409) (lf 1843409)) (node (lf 9298262528114529304756) (lf 9002749773083725561864) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145171) (lf 954870336271843392) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 94569274638376) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 8707800028486463782924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 1153049058962374692) (lf 10000375941)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1044926383417786406) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 864780749122306076) (lf 140753058463814) (lf 42333143965709)) (node (lf 3020201997) (lf 86871887822876) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 9298077847537477845046) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 140751448268880) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940553) (lf 954857689941966892) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740197) (lf 6420241643651337650206) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 882790748243132424) (lf 1744981) (lf 1744981)) (node (lf 974953) (lf 1153029265873731592) (lf 974953) (lf 974953))) (node (node (lf 253979) (lf 963880277192015939) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 9297969753449839362088) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 140754333843470) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 9076626824669780443150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 1153035864956862502) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 8264916043329066860560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 1153056760912593012) (lf 95118293049477)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 7896161332227578953792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140753462198504) (lf 1130538762238869612) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10182981059645083369476) (lf 918841538044854318) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 98966650126366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 140747891343368) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 8707529812508821061644) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960965571011592206) (lf 13691543628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 109962437656616) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1071941933398343700) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 8560117993903508357140) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1044917583901933590) (lf 1204357)) (node (lf 1008911880251736208) (lf 1135030264486920288) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 9298023808193998979228) (lf 8264925065921484406828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 828752501791981604) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454791) (lf 900799095143424016) (lf 9076843020541638803512) (lf 92918464454791)) (node (lf 7046897705) (lf 8265006115321614434320) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 7527136372163099492404) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 783718705078321192) (lf 11745239183) (lf 11745239183)) (node (lf 3154452497) (lf 105563585773596) (lf 3154452497) (lf 3154452497)) (node (lf 53331750395921) (lf 138551887888456) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329169461) (lf 9002641686692668473352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 864791188308672547) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 9298122870339612098590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696393) (lf 1130531059214909452) (lf 696393) (lf 696393)) (node (lf 3547567) (lf 9076626823570268815372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 9002839860469435924516) (lf 2483101701)) (node (lf 95119098552453) (lf 6346391609265000529936) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575609) (lf 7822284272944942678060) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 1107975678689460260) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 9664225296) (lf 8707908145663846449220) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 117657408552976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249731208) (lf 8265105214304626065460) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484301) (lf 135250333057094) (lf 16980484301) (lf 16980484301))) (node (node (lf 44531361882121) (lf 11275624488) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 117658213859356) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 138553498501216) (lf 114912724066449) (lf 114912724066449)) (node (lf 65428660084791) (lf 8560036922513145774088) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237141) (lf 1008911880586788928) (lf 1237141) (lf 1237141)) (node (lf 12953526455) (lf 7379481348182792060968) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 882790748645785614) (lf 2056403) (lf 2056403)) (node (lf 3211543) (lf 9003056020057410568204) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 7674674288259443916838) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7895963147455695224848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 9298113870836938735660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 1071947981182058534) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 9076843033735778336848) (lf 42334217805837)) (node (lf 95119232770189) (lf 7379454319987958022172) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 123157516910646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 1071984265065775208) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 7527046288075924013086) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 936833943771676680) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597305) (lf 8560226073697495678984) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269899) (lf 13423108168) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 7896026211044618059816) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 936826793187917838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 9076861025044543668262) (lf 11208302727)) (node (lf 31338833174565) (lf 7527055287578597376016) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1130534360702631992) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 918841536971112478) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 7822203199355556839452) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 8265105220901695832128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753327947984) (lf 1130537662861443182) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 99516339626131) (lf 1008913530592428078) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 7379562407478526738462) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 9076473701182937939980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12819095695) (lf 963886874261880899) (lf 12819095695) (lf 12819095695)) (node (lf 8389140541) (lf 112161460944936) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 140747421474836) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 1044916484390305812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 9076861016248450646038) (lf 1204359)) (node (lf 417827) (lf 16912769148) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 90170355925028) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 918841536031588368) (lf 1153056756886061112) (lf 9731907717)) (node (lf 92919941079177) (lf 7822320286348798918672) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899512329) (lf 9298023803242437673012) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 140750642700356) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 864783491727163427) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444817) (lf 8265042150715703230492) (lf 4362444817) (lf 4362444817)) (node (lf 1513262256791027728) (lf 116561923440716) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104664461525) (lf 639585918575034376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 6420241649148895789096) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 1098963530625744908) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 8560172032700990390284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 1044925280483328036) (lf 4630618117)) (node (lf 125905424130181) (lf 7379409277394614468624) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559289) (lf 105564659515436) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 828753601303609382) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 756694358065217564) (lf 1044949469739221062) (lf 11476787339)) (node (lf 11745468587) (lf 6198817663272125448220) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1044949473161969744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956877) (lf 810742501865848876) (lf 9731956877) (lf 9731956877)) (node (lf 31339638579221) (lf 6641584558137745408030) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085524113) (lf 698139315229851656) (lf 123709085524113) (lf 123709085524113)) (node (lf 135805928259766) (lf 7231952413996934955016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1515671) (lf 12885450816) (lf 1515671) (lf 1515671)) (node (lf 12416622761) (lf 8264925063722461151272) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 936833944174329870) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 6789068429939049660430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 9076626837863919976486) (lf 1006706695)) (node (lf 100616656707719) (lf 6420241635954756255760) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 117659287601196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 140754334040102) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 1008913529384468508) (lf 1153051260938453072) (lf 95118293049483)) (node (lf 130303739076749) (lf 9297915703657241051164) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248936169) (lf 1108013062084804712) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161436819) (lf 11544059948) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 7084333437505344225310) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1062934733338279944) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072827) (lf 1153035862943596552) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 963882481382768716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 7822284270745919422504) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130511268542185492) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 9076861011850404134926) (lf 3227943) (lf 3227943)))) (node (node (node (lf 747680011046158471) (lf 878288798419763216) (lf 9002893914660080746552) (lf 747680011046158471)) (node (lf 2751782921) (lf 95667175669776) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504384708614) (lf 7896107279136445759534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 140749837656120) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 963859941058854942) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 7379508363183486566428) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730767) (lf 123158187999296) (lf 16040730767) (lf 16040730767)) (node (lf 16443662547) (lf 140754334629998) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 13087653934) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 8265006123018195828766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1130493675819008012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050817) (lf 8707601870102859120652) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953313437) (lf 1135023665269669972) (lf 12953313437) (lf 12953313437)) (node (lf 8389107757) (lf 116559507521576) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 828747553654112278) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 1153055654958497812) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 8560036930209727168534) (lf 90117)) (node (lf 1286289) (lf 1008923977362178134) (lf 1286289) (lf 1286289)) (node (lf 16980123837) (lf 138549740404776) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 1130531059885998102) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740061023700435124228) (lf 878296495001272336) (lf 1098979471933358136) (lf 9740061023700435124228)) (node (lf 3825541157) (lf 7379517363785671557136) (lf 3825541157) (lf 3825541157)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 1130517868833275972) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961448974183116652550) (lf 1135014319085289502) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 8264961085922410414108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130855844003982) (lf 7896161336625625464904) (lf 130855844003982) (lf 130855844003982)) (node (lf 9224480056519836713138) (lf 6124949611188743929864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 954862087988478004) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 109961766567966) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167561) (lf 882790748511567884) (lf 5839167561) (lf 5839167561)) (node (lf 3195139) (lf 8707610877302113878028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8781397866791225835556) (lf 1597579)) (node (lf 1351717) (lf 7084252365015470014480) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7822239236948668891180) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111941) (lf 963849490866397200) (lf 1098986069003124804) (lf 110512261111941)) (node (lf 101716168319113) (lf 7896125277042280857616) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028745) (lf 9298059832039456702516) (lf 7047028745) (lf 7047028745)) (node (lf 15906726093) (lf 138004279394374) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 918826693899681832) (lf 1187857) (lf 1187857)) (node (lf 1369129474045837328) (lf 8265060165114212745244) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 15101206729) (lf 9298122900026426048596) (lf 15101206729) (lf 15101206729)) (node (lf 1135041812513980596) (lf 7674584199774221926408) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 918839882200670272) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 7822194198753371848744) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 698139315632504846) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 1044912086343794700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 9076734923155465437220) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 6346436645261274316816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 109962706092076) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 137999849930790) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740152582155) (lf 878297595318222876) (lf 140751447654470) (lf 24740152582155)) (node (lf 15771984011) (lf 7895918118056491204636) (lf 15771984011) (lf 15771984011)) (node (lf 1663115) (lf 109963377180726) (lf 1663115) (lf 1663115)) (node (lf 201218077835310) (lf 1130534362313244752) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 9731940489) (lf 918828887084204067) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 8264898036627138740254) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130494775062216712) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 882780298453483528) (lf 7986913385) (lf 7986913385))) (node (node (lf 1515657) (lf 954873083104755784) (lf 1515657) (lf 1515657)) (node (lf 516147) (lf 7379508369780556333096) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1130534357884059662) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 7231952417295469838350) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1044926379994955814) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 7527046280379342618640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907571875973) (lf 98967723868206) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 936849887965347896) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293082253) (lf 13087506460) (lf 9076870070726705397868) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919761) (lf 1099008061853302892) (lf 17248919761) (lf 17248919761))) (node (node (lf 46732801187861) (lf 900827139535339566) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 7527082316872943042590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1130537656016338952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675216444) (lf 1152999579327774732) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117414155484147122316) (lf 1135019264605519907) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 7822320299542938452008) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 9002758786880050085908) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 9002839852772854530070) (lf 77978150488493595035746308)) (node (lf 1581201) (lf 14362001475) (lf 1581201) (lf 1581201)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 140754333909014) (lf 876647) (lf 876647))) (node (node (lf 9740205152083120300038) (lf 819734301515366416) (lf 9002947957855609290808) (lf 9740205152083120300038)) (node (lf 57728185999397) (lf 100065222246416) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047028807) (lf 123156980039726) (lf 7047028807) (lf 7047028807)) (node (lf 15638012073) (lf 1130533261996294212) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731956871) (lf 774711505823563816) (lf 9731956871) (lf 9731956871)) (node (lf 4362461229) (lf 7896071240443822080028) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 117661166649416) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 7674476113383164837896) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 112160789856286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712777) (lf 936833944040112140) (lf 712777) (lf 712777)) (node (lf 3326211) (lf 8560117989505461846028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3539291) (lf 7674674287159932289060) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 8264843985735028801552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864796144030826654) (lf 100067101294636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990819) (lf 1130534359360454692) (lf 1990819) (lf 1990819))) (node (node (lf 13490266249) (lf 1134996725959720976) (lf 8781587035567761784900) (lf 13490266249)) (node (lf 828755251310133384) (lf 8265096187314162008080) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035209) (lf 7896161325630509187124) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484325) (lf 138004682096710) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898505) (lf 1008913530189774888) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 116558702215196) (lf 12148170899) (lf 12148170899)) (node (lf 1712273) (lf 138552693194836) (lf 1712273) (lf 1712273)) (node (lf 1135041811574325428) (lf 1153011673687425032) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782210711) (lf 963875879145439267) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974313) (lf 6641611585233067819048) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 9002947933666353479692) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 9076861023945032040484) (lf 11074117765)) (node (lf 30239724216359) (lf 7379454313390888255504) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130531060959739942) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 900809546141335580) (lf 1108015258624950342) (lf 42334217707533)) (node (lf 7315234853) (lf 6346436651858344083484) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 112162400469046) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 140754334384208) (lf 1958119) (lf 1958119))) (node (node (lf 936828446616682632) (lf 963864889196724268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 6641602572536254922782) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852433477) (lf 1130511267736879112) (lf 7852433477) (lf 7852433477)) (node (lf 7986815033) (lf 936823494653034504) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286299) (lf 963880284506996808) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 98967321215016) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 738675560972320788) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 1153022669206519822) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 8781695105466144456742) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 94567664025616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 100067235512366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 1062950677531951160) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 810737553727979550) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468879) (lf 6715398554930970476572) (lf 3154468879) (lf 3154468879)) (node (lf 8117504253868195217548) (lf 8265096213702441074752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723298000) (lf 140753327317100) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10537312403) (lf 954870335063883822) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 7527091324072197799966) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 140754333794312) (lf 7986667591) (lf 7986667591)) (node (lf 141304224719069) (lf 6789077436038792790028) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399830) (lf 13690830915) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 7822338313941447966760) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1130534358286712852) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 9002839851673342902292) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 9076734915458884042774) (lf 1335429)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1130504672546062372) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499207) (lf 900809545336029200) (lf 1153049060304551992) (lf 110510650499207)) (node (lf 7046766601) (lf 9298023783451228373008) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 7822284277342989189172) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 1107993270875504708) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 878297596123529256) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 7527172387765978988572) (lf 4362461201) (lf 4362461201)) (node (lf 53331750363153) (lf 7896161338824648720460) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 9076428662987640897544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777031044682629126) (lf 864791194952532022) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 117658348077086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794697) (lf 1062934733606715404) (lf 794697) (lf 794697)) (node (lf 3383707) (lf 1153022669072302092) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 1153022670682914852) (lf 4630585349)) (node (lf 125905692598437) (lf 6420178585559972954128) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 7896071249239915102252) (lf 17248559295) (lf 17248559295)) (node (lf 7852597349) (lf 1130538757407031332) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 13087408144) (lf 9076843027138708570180) (lf 9597722763)) (node (lf 1044936279962468488) (lf 9298167898639304491024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127556839309448) (lf 117659824472116) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980484269) (lf 138005219033158) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 13087604776) (lf 5435957261) (lf 5435957261)) (node (lf 16308920467) (lf 123155772080156) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 698134917183275016) (lf 15101206733) (lf 15101206733)) (node (lf 135805995245751) (lf 8707610875103090622472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10134659209) (lf 1008913531800387648) (lf 10134659209) (lf 10134659209)) (node (lf 12416639145) (lf 7527055300772736909352) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 1130511268139532302) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 9076842996352382992396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 8560118003799113007142) (lf 13221798021)) (node (lf 100617059377319) (lf 8264898028930557345808) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 116559775957036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1098969578946330662) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 954870333855924252) (lf 1153049061915164752) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 7527028272577902870556) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 7527172407557188288576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 1130534363923857512) (lf 16040960233) (lf 16040960233))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 7822194193255813709854) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1130517864806744072) (lf 134704470319301) (lf 134704470319301)) (node (lf 958521) (lf 8707800026287440527368) (lf 958521) (lf 958521))) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 8264961092519480180776) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 828747553519894548) (lf 16980386013) (lf 16980386013)) (node (lf 3326245) (lf 1044913185855422478) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 734172510832263184) (lf 882806686732550200) (lf 10134610055)) (node (lf 22542605918217) (lf 7822203192758487072784) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664485213765386246) (lf 105564793733166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 1130537659237564472) (lf 15638257831) (lf 15638257831))) (node (node (lf 7526974222789667537028) (lf 954852741804097566) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468943) (lf 7895990175650529263644) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898083468) (lf 9298122889031309770816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 1108016360619688046) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 1135002774548742190) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7527136360068471586846) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1130484879725854732) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 6125057699778824273932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579343) (lf 963886881576763476) (lf 14966579343) (lf 14966579343)) (node (lf 4094074909) (lf 7896161319033439420456) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 140754333892628) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 9002947938064399990804) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 6789149506826970382372) (lf 1335431)) (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 7822230229749414133804) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 137999715713060) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454789) (lf 954852740864573456) (lf 936856480001867844) (lf 92918464454789)) (node (lf 128104447402149) (lf 7896107262643771342864) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 140754334285892) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480967) (lf 878307491728326696) (lf 10671480967) (lf 10671480967)) (node (lf 4362412049) (lf 9298059818845317169180) (lf 4362412049) (lf 4362412049)) (node (lf 14027432137) (lf 9298122895628379537484) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 7674485120582419595272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 12215148598) (lf 14429642899) (lf 14429642899)) (node (lf 3825655861) (lf 6641602578033813061672) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 1130537656284774412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293449) (lf 9002893890470824935436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 8560226089090658467876) (lf 2483200005)) (node (lf 99517413499013) (lf 7526983229984559317008) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 7527172396562072010796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1130504672680280102) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 878294296783290396) (lf 1062963868517138502) (lf 13624270987)) (node (lf 11611234443) (lf 6346391615862070296604) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 7822284278442500816950) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 1130531063778312272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059469) (lf 819749701120606252) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 6715371534432717832222) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 698140414741495816) (lf 14027399313) (lf 14027399313)) (node (lf 135805928128694) (lf 7674674271766769500168) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12416376969) (lf 13087801408) (lf 12416376969) (lf 12416376969)) (node (lf 12953526441) (lf 9297942731852075089960) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1044920335231418382) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 675618014128947214) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1153022670817132582) (lf 1543577607)) (node (lf 127005875314855) (lf 6641602564839673528336) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 123156845821996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 882806692436803640) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 1134996726765027356) (lf 1153056758496673872) (lf 112710479093899)) (node (lf 846771849111306380) (lf 92369446043676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 9298059838636526469184) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927441) (lf 1130538761970434152) (lf 16040927441) (lf 16040927441))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 7379481342685233922078) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1130533257969762312) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 1153049057083326472) (lf 2056435) (lf 2056435))) (node (node (lf 10537312397) (lf 963882476215304259) (lf 10537312397) (lf 10537312397)) (node (lf 1466539) (lf 8265006128515753967656) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 85222083837972) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 1153055654555844622) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 756694357259911184) (lf 9076680890955053170744) (lf 1122313)) (node (lf 7046766631) (lf 7822230214356251344912) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 109962840309806) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996326) (lf 140754334187576) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 7527046286980976582788) (lf 963857187447791646) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015105872015) (lf 7896017197248293535772) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681615) (lf 138551351017536) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 1130538762775740532) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 819754099167117364) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 9298023791147809767454) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254360342678) (lf 747682759690207244) (lf 135254360342678) (lf 135254360342678)) (node (lf 17248821441) (lf 9002749775282748817420) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302673) (lf 1135023667417153620) (lf 1302673) (lf 1302673)) (node (lf 8389107741) (lf 8265105207707556298792) (lf 8389107741) (lf 8389107741)) (node (lf 17248821471) (lf 1130504671606538262) (lf 17248821471) (lf 17248821471)) (node (lf 3506497) (lf 6789140491931134230550) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 828744799506333718) (lf 155653)) (node (lf 1581213) (lf 1135024764781297750) (lf 1581213) (lf 1581213)) (node (lf 12685058221) (lf 6715398563727063498796) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1062934734277804054) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 783715955024183312) (lf 1107986671322316856) (lf 9740205138888510980100)) (node (lf 2751766537) (lf 7822239221555506102288) (lf 2751766537) (lf 2751766537)) (node (lf 5436416071) (lf 116559910174766) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1044942876092203076) (lf 15638241481) (lf 15638241481))) (node (node (lf 96216999387275) (lf 10940039198) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260750) (lf 9297978754052024352796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978771065159822) (lf 9298113886230101524552) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007157) (lf 6789032397843495747592) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 1008905283517022260) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 7822338308443889827870) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 1130511268005314572) (lf 712789) (lf 712789)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3359067) (lf 9002758795676143108132) (lf 1335443)) (node (lf 29140078370853) (lf 7379400270195359711248) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315))) (node (node (lf 11342585993) (lf 963877532305375248) (lf 140750642266180) (lf 11342585993)) (node (lf 128105521160357) (lf 8265060158517142978576) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 109963242962996) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 129752774836294) (lf 15906726061) (lf 15906726061))) (node (node (lf 9346855575561) (lf 918841537642201128) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 1712329) (lf 117661971955796) (lf 1712329) (lf 1712329)) (node (lf 1135041812513849524) (lf 8560027915313891016712) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429642887) (lf 954868685058244672) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 8264916056523206393896) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 698140415144149006) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 1107962482066505740) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 1153035864822644772) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 6420223621556246741008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 936839992360697894) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 810737553593761820) (lf 1099005860212703302) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 8264852999531353325596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 7822338321638029361206) (lf 15772246155) (lf 15772246155)) (node (lf 201218077802542) (lf 1130537660848177232) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 114908697043081) (lf 918828892922937388) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 9297915704756752678942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 828747552714588168) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 7674728314962298044424) (lf 974965) (lf 974965))) (node (node (lf 101165137297544) (lf 954873085252239432) (lf 101165137297544) (lf 101165137297544)) (node (lf 1007679) (lf 7822230227550390878248) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 1130537656418992142) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 7674674275065304383502) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 8560226090190170095654) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 7822194185559232315408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377247941) (lf 7379517380278345973806) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1130517868027969592) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479126669) (lf 756694358199435294) (lf 9076897092324469669996) (lf 112710479126669)) (node (lf 1062952877763625100) (lf 7895981168451274506268) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 9298077853035035983936) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248886993) (lf 1130537662727225452) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182836931262867980292) (lf 918829986595848227) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1107970729612066824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 6789068428839538032652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302559) (lf 1135019267223158860) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 7896107275837910876200) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 828743699994705940) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 9076626829067826954262) (lf 1106053)) (node (lf 1843345) (lf 14362894422) (lf 1843345) (lf 1843345)) (node (lf 16980091053) (lf 7822203208151649861676) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 747687708499165220) (lf 843811) (lf 843811))) (node (node (lf 9740205152083120300036) (lf 864780748316999696) (lf 9076734934150581715000) (lf 9740205152083120300036)) (node (lf 57727112224777) (lf 7527136352371890192400) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528713) (lf 138550143057966) (lf 4899528713) (lf 4899528713)) (node (lf 1049465172316979368) (lf 1071964473856475204) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938927759) (lf 774711499381112872) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154485265) (lf 8265006121918684200988) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395977) (lf 9298167929425630068808) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566517) (lf 8559919828922833928200) (lf 8389566517) (lf 8389566517))) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 7896161313535881281566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 1130517865075179532) (lf 6510256201) (lf 6510256201)) (node (lf 3350935) (lf 8707691942095406694412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8560118002699601379364) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 85771570872336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1098968479434702884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454313395251101828) (lf 1135014318145765392) (lf 9002947964452679057476) (lf 7379454313395251101828)) (node (lf 1044936279962468516) (lf 9298113855443775946768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557309112516) (lf 8265096207105371308084) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906676941) (lf 134150821412934) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 1134999476013858856) (lf 5435957263) (lf 5435957263)) (node (lf 16308936883) (lf 8265105201110486532124) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 123159664394326) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 963875884313002048) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639157) (lf 6715398561528040243240) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 828747553117241358) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 9076734909961325903884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 1153055656032239652) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 7527028265980833103888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1062940781927301158) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888517) (lf 900827138327379996) (lf 140753998102598) (lf 24740957888517)) (node (lf 7315234829) (lf 6715371533333206204444) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 1062977065811017832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 963864884029186092) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7084324430306089467934) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 85221278531592) (lf 5704818709) (lf 5704818709)) (node (lf 974905) (lf 1044909887320539144) (lf 974905) (lf 974905))) (node (node (lf 1302683) (lf 1135017068199903304) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 7379517376979811090472) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1130493676355878932) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 882783596988366862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9003056034351061729318) (lf 9597689991)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 7822284274044454305838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1130533261190987832) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 819744752982736926) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 7379481341585722294300) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 9298113881832055013440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140753462198480) (lf 140754334613612) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12147925139) (lf 963865983540813870) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 8264961087021922041886) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 698136016963354636) (lf 5839052823) (lf 5839052823)) (node (lf 141304224653533) (lf 7674521151578461880332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777399822) (lf 13691805772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7896125290236420390952) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423)) (node (lf 3424567) (lf 9076626827968315326484) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 9003056025554968707094) (lf 1597573)) (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 882795697320525860) (lf 1990885) (lf 1990885))) (node (node (lf 11342520455) (lf 900827137522073616) (lf 9076861034940148318264) (lf 11342520455)) (node (lf 57728185999369) (lf 105562780467216) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 7896071253637961613364) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 810740302842593320) (lf 10671480971) (lf 10671480971)) (node (lf 4362444841) (lf 7822320292945868685340) (lf 4362444841) (lf 4362444841)) (node (lf 1513262256791060552) (lf 8265096220299510841420) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 1152998479547695112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044238822162438) (lf 954863187500105782) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634376) (lf 1130533258238197772) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3178761) (lf 882782497476739084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 99517145063557) (lf 6641539514444890226704) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559225) (lf 8265006130714777223212) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 140748495478820) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 734173611149213724) (lf 9076861041537218084932) (lf 11476770955)) (node (lf 1044936279962452104) (lf 123154966773776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557309112456) (lf 9298167918430513791028) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906480301) (lf 17181139014) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 783720904101576748) (lf 5435957257) (lf 5435957257)) (node (lf 8929043885775664726162) (lf 138548935098396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 1130480481410842632) (lf 14027432081) (lf 14027432081)) (node (lf 135805189939383) (lf 9002758780282980319240) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416376981) (lf 1135012670153392192) (lf 12416376981) (lf 12416376981)) (node (lf 106115288703145) (lf 7822203205952626606120) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 85221681184782) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 9076861010750892507148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 8707691956389057855526) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 9297915697060171284496) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130537658029604902) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 963859940924637212) (lf 8781713142954398154832) (lf 95117487743115)) (node (lf 103915460010125) (lf 7822176177757792567324) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 7822320312737077985344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248936173) (lf 1099005862830047336) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161191059) (lf 1135014320024813612) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7895981169550786134046) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1044920334828765192) (lf 117112149942421) (lf 117112149942421)) (node (lf 860217) (lf 9002947931467330224136) (lf 860217) (lf 860217))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564843) (lf 9297978760649094119464) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130504671472320532) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 8560226076996030562318) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 878287698908119056) (lf 7674728341350577111096) (lf 11208351879)) (node (lf 57727112241189) (lf 7895990169053459496976) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 7527172397661583638574) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1107986673805738040) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 954849988058832926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 117660629778496) (lf 14027415695) (lf 14027415695)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312389) (lf 11678277678) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254830145746) (lf 698140415009931276) (lf 135254830145746) (lf 135254830145746)) (node (lf 9335178535360133824700) (lf 6789140486433576091660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 1008922875703066708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 8265096200508301541416) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 738675561106538518) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 9003056024455457079316) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 7674593222366639472676) (lf 1597575)) (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 936838892849070116) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 954842291477438480) (lf 1044942872669372484) (lf 110510650499205)) (node (lf 101716168335497) (lf 9298059812248247402512) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047094345) (lf 7527172400960118521908) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 114359611818054) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 900812289282998307) (lf 11745222791) (lf 11745222791)) (node (lf 1369129474180087848) (lf 109961632350236) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15101206733) (lf 117661435084876) (lf 15101206733) (lf 15101206733)) (node (lf 139104664330421) (lf 1152999579059339272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546503) (lf 12214362166) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 7084324435803647606824) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 1107970729880502284) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 9076680866765797359628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 8707800041680603316260) (lf 4630683653)) (node (lf 125906229502117) (lf 7822131135164449013776) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 7822320301741961707564) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 882796796832153638) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 774708756574732316) (lf 1071971067906097222) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 6641539521041959993372) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1062963871671484496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956873) (lf 864785697394393132) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 7379454321087469649950) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 738675560167014408) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 8560117987306438590472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220745) (lf 918844280247222307) (lf 1220745) (lf 1220745)) (node (lf 864792845495992488) (lf 95668786282536) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 1130531059349127182) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 9076473702282449567758) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 882796791127900198) (lf 2617319431)) (node (lf 100617059360903) (lf 6715389541134645952528) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 138550008840236) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1130511270958104632) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 1135014318951071772) (lf 9076861061328427384936) (lf 112711552835723)) (node (lf 1062952877763674276) (lf 6420241642551826022428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 109964048269376) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936145) (lf 140754334580840) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 7895990176750040891422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 1071941932593037320) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056427) (lf 9076861008551869251592) (lf 2056427) (lf 2056427))) (node (node (lf 14832345237) (lf 963882483530252364) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 9298023796645367906344) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 137998641971220) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541129293831) (lf 878294295977984016) (lf 1153029269094957112) (lf 22541129293831)) (node (lf 31338833174537) (lf 8264952072126085890064) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 7822338317239982850094) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 107762541969476) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 7822338331533634011208) (lf 16040845455) (lf 16040845455)) (node (lf 16577880275) (lf 140754334679156) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 864790095440904244) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830145686) (lf 1130494775330652172) (lf 135254830145686) (lf 135254830145686)) (node (lf 141304157438144) (lf 9076536751577721241612) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1581215) (lf 14227767363) (lf 1581215) (lf 1581215)) (node (lf 12953559221) (lf 117659019165736) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 882790749182656534) (lf 15101305041) (lf 15101305041)) (node (lf 3522881) (lf 7674584207470803320854) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 7674674279463350894614) (lf 90119)) (node (lf 1843357) (lf 1135024762163740739) (lf 1843357) (lf 1843357)) (node (lf 12685058205) (lf 7084333445201925619756) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1071941933532561430) (lf 876645) (lf 876645))) (node (node (lf 79791760605864921497911300) (lf 810737552788455440) (lf 8560226100085774745656) (lf 79791760605864921497911300)) (node (lf 7046766629) (lf 7896026197850478526480) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 1130531062973005892) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731956875) (lf 10603749406) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 7379562406379015110684) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783577230) (lf 116561655005256) (lf 130856783577230) (lf 130856783577230)) (node (lf 8389566579) (lf 7231754255613330292744) (lf 8389566579) (lf 8389566579))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 7896125284738862252062) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510272585) (lf 85221546967052) (lf 6510272585) (lf 6510272585)) (node (lf 3260675) (lf 828739301948194828) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1153012775078117412) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 7526974222785304559632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283))) (node (node (lf 13490069641) (lf 1008895936393117712) (lf 8560226106682844512324) (lf 13490069641)) (node (lf 128104447385737) (lf 112159850332176) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 7822338320538517733428) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 138004547862598) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973581) (lf 954870334661230632) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 112160655638556) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 9298167936022699835476) (lf 14027399313) (lf 14027399313)) (node (lf 1103514964915290292) (lf 8707601867903835865096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429905047) (lf 954868679756505152) (lf 14429905047) (lf 14429905047)) (node (lf 4362543145) (lf 9297933724652820332584) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 738675560569667598) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 8560226075896518934540) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 9003056033251550101540) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 6715371526736136437776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 7896125292435443646508) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1130517866820010022) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 819744752848519196) (lf 1108013059601662022) (lf 24740957921293)) (node (lf 1417261) (lf 9297870667660967264284) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 1130538760359821392) (lf 1958123) (lf 1958123))) (node (node (lf 14026940557) (lf 918841537910636588) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 92369580261406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1130504670667014152) (lf 16309182611) (lf 16309182611)) (node (lf 7986913337) (lf 8560172030501967134728) (lf 7986913337) (lf 7986913337))) (node (node (lf 237595) (lf 963880282359513160) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 8264952085320225423400) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 140747891392526) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 9002839848374808018958) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 8707800042780114944038) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 7895981161854204739600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747289221) (lf 7527091332868290822190) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1044936279022436408) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 774708756708950046) (lf 1153056760375722092) (lf 112711552868493)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362330144976) (lf 1108015261108060268) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10182981046450943836164) (lf 918829992434565166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857884217955877012) (lf 9297969747952281223198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1130538755527983112) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852565098911132447113276) (lf 7674512144379207122956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551816850382935736334) (lf 1135019269370642508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 9298059825442386935848) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130533258775068692) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 7674674278363839266836) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7674728322658879438870) (lf 1138821)) (node (lf 1843393) (lf 1135030262339436640) (lf 1843393) (lf 1843393)) (node (lf 16980091037) (lf 7895990184446622285868) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907719) (lf 864770297789153296) (lf 9003056044246666379320) (lf 9731907719)) (node (lf 3825541129) (lf 7822284257551779889168) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1098986071620747332) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 878296496611885096) (lf 10671497359) (lf 10671497359)) (node (lf 4362461225) (lf 9298023790048298139676) (lf 4362461225) (lf 4362461225)) (node (lf 44535388905489) (lf 123158724870216) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852433461) (lf 8707493781512778776584) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836371475) (lf 13087703092) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 116558836432926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1044920335097200652) (lf 794709) (lf 794709)) (node (lf 3514795) (lf 9002839847275296391180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8707691955289546227748) (lf 1409359877)) (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 7527136367765052981292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1130537657895387172) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 10939924496) (lf 1153035866970128452) (lf 1138699)) (node (lf 1044928033423917192) (lf 116557896908816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114362699776136) (lf 116560312827956) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676909) (lf 138005084799046) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 1135014319756378152) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 9298122869240100470812) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 138552827412566) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 7674593206973476683784) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 963877535526600768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 7084333443002902364200) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 1130504671069667342) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 1153035863212032012) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 828753595599355942) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 7822176171160722800656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336097181701) (lf 8265096202707324796972) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 1130533259983028262) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932933) (lf 918841536836894748) (lf 9003056057440805912656) (lf 42333143932933)) (node (lf 59926403915789) (lf 7084306414808068325404) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958063) (lf 1130533264412213352) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 7379472335485979164702) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433429) (lf 137997836664840) (lf 7852433429) (lf 7852433429)) (node (lf 958569) (lf 140746615734280) (lf 958569) (lf 958569))) (node (node (lf 1269907) (lf 1135017070347386952) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 7822239234749645635624) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045)) (node (lf 3260709) (lf 7674728318260832927758) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 1153049059096592422) (lf 10134560903)) (node (lf 2751782949) (lf 7379481334988652527632) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 7896071250339426730030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1071957876786708536) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 864780749256523806) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154436111) (lf 7527055294175667142684) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898132620) (lf 116561118134336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753462165712) (lf 1099009161364930670) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14295408787) (lf 1008901984982138926) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 1130481581190922252) (lf 7986667543) (lf 7986667543)) (node (lf 9445872513900345131196) (lf 8707538819708075819020) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671546511) (lf 963886879429279828) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 9298077839840896450600) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1107970730417373204) (lf 1827031) (lf 1827031)) (node (lf 3506487) (lf 7674728321559367811092) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 9076843001849941131286) (lf 1138823)) (node (lf 352291) (lf 15033983072) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 1130511269615927332) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 918823943845543952) (lf 1153055657374416952) (lf 13490004103)) (node (lf 101716168335525) (lf 7527172381168909221904) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028805) (lf 8265006135112823734324) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023324234301610) (lf 140750642962500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 819747502097350696) (lf 11745222795) (lf 11745222795)) (node (lf 3020234769) (lf 7896107269240841109532) (lf 3020234769) (lf 3020234769)) (node (lf 1513254010118275088) (lf 9298113888429124780108) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 134706483601589) (lf 6789041405042750504968) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546515) (lf 1008906383028650038) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558581) (lf 138549069316126) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1071941932861472780) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 7674728317161321299980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 936838887815823396) (lf 2483134469)) (node (lf 125906229469349) (lf 7084261372214724771856) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 9298023798844391161900) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 140754334023716) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 878288799225069596) (lf 1153055658179723332) (lf 13624254603)) (node (lf 3154485291) (lf 138548129792016) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 123157382692916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590605) (lf 17181925446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724190736521) (lf 878297596391964716) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 6346436652957855711262) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 698136016694919176) (lf 15101206729) (lf 15101206729)) (node (lf 135805928259798) (lf 1153012773199069192) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237129) (lf 12886237248) (lf 1237129) (lf 1237129)) (node (lf 12953526453) (lf 7895990182247599030312) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 137998239318030) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1153051256375050252) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3309935) (lf 9002839861568947552294) (lf 1105927)) (node (lf 127005338443943) (lf 92368640737296) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1107976778201088038) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 1008895937198424092) (lf 9076861048134287851600) (lf 112709673787531)) (node (lf 130304812884133) (lf 8264898035527627112476) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 7896107289032050409536) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960209) (lf 1130537662458789992) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161207443) (lf 11543085091) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 94568603549726) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 1130531058946473992) (lf 134705007206597) (lf 134705007206597)) (node (lf 1024123) (lf 9076734907762302648328) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606868) (lf 954875284275494988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 100066832859176) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 882790749048438804) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1153035863346249742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 734173610343907344) (lf 8707746009480191049784) (lf 11208417415)) (node (lf 3825541159) (lf 8264925050528321617936) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 7822320302841473335342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1130538758749208632) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 954870333990141982) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966988943) (lf 9298167925027583557696) (lf 14966988943) (lf 14966988943)) (node (lf 16577896691) (lf 140753461534830) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 11677491246) (lf 12147990677) (lf 12147990677)) (node (lf 93696104703966975552176150) (lf 7896071241543333707806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122060220809366) (lf 738675560435449868) (lf 122060220809366) (lf 122060220809366)) (node (lf 17249050849) (lf 7674584201973245181964) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302685) (lf 1008922877850550356) (lf 1302685) (lf 1302685)) (node (lf 4094009373) (lf 9298113868637915480104) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 747682760361295894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 9076861015148939018260) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 8560036937906308562980) (lf 1204363)) (node (lf 1400995) (lf 5829873768000938803216) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 98967589650476) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1130517866685792292) (lf 1892547) (lf 1892547))) (node (node (lf 11342520453) (lf 954870333050617872) (lf 1062957271447289924) (lf 11342520453)) (node (lf 128105521160359) (lf 109960827043856) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416009) (lf 7822320306140008218676) (lf 5436416009) (lf 5436416009)) (node (lf 13429720636300764741676) (lf 138002668585030) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11745353871) (lf 900812295390167080) (lf 11745353871) (lf 11745353871)) (node (lf 1369119578441187344) (lf 7822338307344378200092) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1712333) (lf 123158993305676) (lf 1712333) (lf 1712333)) (node (lf 134705544077493) (lf 6125057697579801018376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 13087719478) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 7379472340983537303592) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 140747891376140) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 1153029266142167052) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 8781587017975575740452) (lf 4630814725)) (node (lf 125905692565637) (lf 8264852992934283558928) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 7896107278036934131756) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130511269750145062) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 878296495806578716) (lf 1098992666072973382) (lf 1155085)) (node (lf 11745452171) (lf 7084261378811794538524) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1130533262801600592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 900814494413422636) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 7527028273677414498334) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1130493675550572552) (lf 16309199059) (lf 16309199059)) (node (lf 135805122822326) (lf 8707691939896383438856) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1515669) (lf 918844286085726280) (lf 1515669) (lf 1515669)) (node (lf 516157) (lf 6715425583125804515368) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 6125057700878335901710) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 7674728331454972461094) (lf 4764803079)) (node (lf 127005875364007) (lf 7084324422609508073488) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 7896017207143898185774) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 101165472202808) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 10940022812) (lf 1153055660595642472) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919785) (lf 1071986464089030764) (lf 17248919785) (lf 17248919785))) (node (node (lf 46731190509587) (lf 810743601377476654) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 8264925058224903012382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 1130534357481406472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 1153056753664835592) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 1008918477656555596) (lf 12684861581) (lf 12684861581)) (node (lf 2056371) (lf 105564391079976) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 1130517865612050452) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 7674584206371291693076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133315338245) (lf 774708755769425936) (lf 936849882932101176) (lf 40133315338245)) (node (lf 57728185999399) (lf 9297969740255699828752) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528773) (lf 7896125293534955274286) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 138001863196740) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 25840603766799) (lf 25840603766799)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783577290) (lf 9298077857433082495048) (lf 130856783577290) (lf 130856783577290)) (node (lf 16577880243) (lf 140754334695542) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 900818892459933748) (lf 14295670933) (lf 14295670933)) (node (lf 135802102669479) (lf 7896107270340352737310) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 828747552983023628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162371) (lf 1153011673955860492) (lf 3162371) (lf 3162371))) (node (node (lf 1843359) (lf 14228676692) (lf 1843359) (lf 1843359)) (node (lf 12953559213) (lf 9298167911833444024360) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 137998776188950) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 8707601875600417259542) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p37341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b440b87dd08ee48ac2b4856d0e7a4072335d03b0cd646e2926c21d04d1492e3cb8084a493191c3465247a33e0212922c6c1105a215a335d037051e19ac81552438ab60d64393466b84da19ac920c279203948fe40791b2a36f017c91380848cd7017c21f821d0ce645ac1348ffd06d60dfc82191f30ae22034409886110aa1e543d98085000a0652046c21500ba19ac8db408b81160004046523d86fe09a291dc6f70ed21c82822c6df20891cf639e83891ff948e60df8fdea46f1edc3e1523585820f9a8cfd19f100548ce019920ca4631bdc39b51b9a37240ea917c2150cda093a911c67322d546a610a836d2352022a8dcd03700be488c815922f203a0874339829f04d20dfc8dc522fa45240da916c2ef0499488e02f843f0e9a1d4c045904320821e743cd86710dee1fd441688170fba48ac80e922d0712488c7fe522d887e1cf488e8569207e199423b522b887e0854336824f08ee0dac2b4873ca373410c8dc9224a453017c04592278f3a1fd440b91b2a44b10fc334856b08ed488e2b68472a443482c044521f90c248763ca8088a43744e440752198fea205a90bc82d0fb948568d891891079484e01781b11fbd4846178824ca41f188c390520d887a18f42a58456a4171e74904c7f5102e46c2903c43f08e5481609181291f82470417e82f523b2139c26d82dd09fe0ffc2f682108afb10fc40984728af715ec2d3857ca40714f42bc52018dee194431651ff837a3f7a8fec54d08ad47d68fa81948ffb11143fe51fb806602228fcc04923ef076c8e04193887e11dc0c991f5a3c6204a8f9c6690ae211da8f8c84323df02241c9c82d0f350e461c883d3072547b60208137239547ae322868ca3d30184058800aa3cf1c841968724a3cb1f643d3c85d0f4d1f6e10a814f06da093c0ca87db23c721543d94369846a061c1b2c36907960d928f0c5ef0ae9477e0bc85d90ac11cae25d85008e4b1cac30a872499db1c343878ceca3bb141c27f80bb0241476e32a82468aab15542dc51d9816603c28ebc6f70e45475637b86510e45474e0658fa8a3a310941c550cfa3a2433c8e89086a19f1d4c86748458fea2112167c861101a46c2114c213006e0b3c11451d18eaa1d3c84551cf8dee44728e6c0b30241472e05980f48e7f1d643be473b8e76187439f51c9843a09ae33c826aa38f10848a2485f888a173c2e884708fdb217c3f651c585ba0b9415d80f2a3871ce439b83890aed470605980f2a37f07440e580f2a37b087c15d8028a37746c48dcd1950115465e02f9196a36f0dbc12751b5803618b28d9c66d236310fc23a51af887e01ac23b51ad86520f9a8d5c21d0cee18b28d4c24f234f1e443ca51a58bda14028d1c06d22fd3c4e09981351e2529fe8d18a7f0e1629ea8d1c70d0e1e2ab28d0c0870f971f2c8cfc8630f2d210642087e590ba1f928cec67f049a466e3c8883c8fc321843f05199a31220728cbc43f08ea021c8cac80d10c21e528c9c4a1090e353a8c8c2b905fd463e00587c910c21dfa8c6c3ef085d462e21e8454a3132184406518786de2f328c2c21304511d863ab8760a3031d6c8c05183887a18d42498454a3031be42dc517f857202e4090517d8e3a1dc207dc1a10be207d207bc0f7001e03ea8bdc5d508b613aa8bcc7190e2618b28bbc3f90d3a1d928bac1c70a9e075a3b9c5db0ee545ce10d80450ca60d5c1518244a2e30144235478580161e143c1516f816e135c07a516d8c8e11a28b5c21d06fa0a7c13445578c6e08a22a9c5530aae16e28b4c5f50421459e05c82f50241459619883e6a2c7175427750d186520e32846d0d1210e1d2484650d18eaa1d34868516188121034123515d888a45728afc4450436014c014435b869e0d6c1f3515d88e2146c237515b8baa16e23d5c8630f5521464308850a2b30ff41084dc39b8637042dc5157a2a620fa8aac65500a611b2404c82d1011454e43187ca8fa71bdc39e415382a60f9a3c6c78d0fa502f60e880bca26714f40d7482390aa208a3e0d1330f8145462e884bb0a3a13aa8a7c2310051451e8a387c08f271f043c9882f0bed453633c8268a29708741355149823e0c128a3c871105d05f60b7817d0051451615c8304a28717542af5141a26a17da89fc8050f4321743d047ad90aa1eb2425c85d109544f637b8720a2771d643b9513990c6200a89bc7b7106144d64338830a26721c4432512ba2562df41028ac8a25707f48955131901220b43e8512f8bb613c23f5c3ff22311ee63f5885f0f7144b60fe8ce6a25707dc58851299006218c41f51278e1a0fd43b1512585720c02891c6110e7144863c7886ca23f02fc34c9118a23b19d439c511387e6444a88dc21f04420f9a88cc2b905c1445e25f85b8a22b1d6420686bd0ee920ee3ab883aa2271d5c2e6870d0ec5444687f842ea21f1fe43dbc8690f6d4436117840505b51fa643487e8a217111c22485b8a21322544498028a20f05743828560a20b0ca4881c2b9080a0f9a880c1c70b9a075a87fc8670ff120ee2e687628ffb1944237479190c21f523c0c7910ff9183e3c0883b0c1d43f60a88028a1f714f42b0486790d2219a87cc7f721ef21c43e047c7906e1f1a87ac0bf05c143ce20282dc8f7b183c41e886110751e3e3c787bca1e3071c2e183ef03ad43be0e485e7083207aa876c69707c216e2875c4c109fd) (ReplayFast.packedGroup 6 0x47f292dc03d23f9467613d919c80fb193403e5105884a4412927c071053a1f6a3efc7f50fbd4926148867ea48b167c2ba5243897613ba904c6750e6d467610a82f1233940ae32f9208800b00140e18474800b00143aa902aa29b08741c4914ca483485433f523f8f0a203a91ec21d06fe19e4132523b8be648e625d84fe8fb708743ed51fd887a18d48fe47af887e1eba2acc01f031115562ac855488af10f422b424f842a093a916c40907cd489e32f920aa4330494043426b80ee08741c4826aa423192c91d52058cbe46c2821c6f70e7140f60178088a077045c0145037842a484281ac6611c39407605b85b89ffb18d432d867e9fbf04bc043447588ea40da791c65f2429215637b865124851f6e33c923c88eb3c8c02f8005091e197c21f87db08e9212633c8736908b0dfc39d480d8f3a211433f47e1908a1e723edc005091e197c1498815101a20b443088430f2a02240459227207a18c433f479b81060b343cd831f105a1f9a3d9c129010519ae03387da8a0f17542b0450390c6212223cc5030b52141a002d037087e001481d87e1091a11fc3358f23206a4074154860900d619b433881bb0382410c7fe8fdf0ad6053c1b981950f6621544098478a3ff040c3d1c8610f45214e42e8852a3d30b3431c84cf03e540fe3ea831e8fc340dc002902b0cd640742468f23207e1f82190c215064140fe13b866d00d615b43ed91fe90b31b043f8c7df0fea21623c1c0af020519ae002903b091a11fc791866b2069115643887f1078d0016002845503861e0a7e0c14f0a9a00f40b447838f06001270fc40506cd387610a827924591f4e2f686028f0711540dc8783203a115402b8ffd1e4640dc336843f0ada11dc40688610f2a06fc7ef802f04f202223c1c45500ae01dc03a8fc11e4640dc0948ffd1e4615b491c802f0f05115681b845500e201bc02b901d0cda40ac7fe843f207d159e2b685668f071e0c042478b8c0a46c23c1c79d0fea205c90344559e4640dc02b845500ee40740d8902b04fa3f7c239c02f24ad1156791902b206e015c7fe84730ada159c22a901c8acf10fc2b3445588aa3c8a239cffd2056015c81b8f230ada0a3c21f84728acf09f43368e1d0ac5115603a845488e7022c239879c8ac70db491742698ac6167c2b34005a076001479181c304d1094633887d2820319b40358215087e02c417791e90f161e243c187f5105a218c40b87dd0f4a11dc1288191020111be222846e9c3b485c23b4269a06e09a470e8e1f0952493a8b5c1030f4e204270fce1f2055387670e87e084d309a43f050418b5e16a42ba4269a05640dc21f806904d24074336903f86da15b423b8815105a1f7413b922e85f70f6c17f4269a06e3874034843f043a19cc3358269206a0dac17d4f778c5a0b0436483049c3b01a4815843f04da0a8480e82150cda0db470e824e9007200c431806b247d0bee2b682fb23fd1f860db8ffc8643093419087d58fc21f5270fc74d20861d4c33891eb208138763ef87f5102e1ebe2b684768cd719cc15086098952492217dc03d0a9a053c22b81951002077e43087ae800b40ec002866a829b16bc2ba407d888a013492e4005a06e0014136805f051e09e4094902b203a3f0410e867304d20dfc81f9042800b40dc02f807d0c5e181403d8e1f1c3a04a40978fc11eee02cc002902b24b6407410e8673053e45ac13382690d1a3ff417d82f506f612bc2b683e7088a01340ef814c800b048c03e903702523f040978f770166017c317860500f6387c70e874d208619c4002901d043a182413382690d1a0bd41c48383095e3ff40ef8445009a15b40a6d205005207940a681928c1319cc02f862f1c3e38743459219206a00cc31e86090111484e25d850483e71a3c34f407d83e601f492051f783b603ca822c14f032901f6339821d03e609b4134807d051e04a48158fc106fe410c81b903f8ce60874136826705fa40fc33182e7208a489481e88150d1e49120f9c1f3206d11560948fc083e7017c22a904303e6407490f8ffd242647da90fc43f06e647cc9179217a42e20528fbc4552086017c90f922483e71154821821d00be048c70f8e1d025204bc7e08f770166489440688610f2a497c0158033005e40d47ef844523ee076c01484e509b605542dc81f3240a473292fc05f01114976273846ca44f04bc7bb8033005e40d47ef84e723ed115682284548afb139426d85b888ab40dc22a901d00ba489c02e857d205606fc044802f1fbd15f602e857ca4b317bc2dc4005800a49622bec089000b00142be92131ff915f602e836d0ada06543d988550af9496e92c802f2471496602e9257a366487e90f880c88ab40dc10e903d0ce210fc02f845504ce09a41b583891ffa495c04480050ada06543d98855102611dc3328129207e0bf47e0525785ce1e743fa885902523f0417e903f0d1e495633286c0a4a719948d851f78092048c09491f71f81115602f843f0246387c70e8129025e3f047bb80b30d0e1a2c90c9035006602243cb88631006115422b84c70a9a3f7c928c1db009203ca90cc0b3043a1114026846d08de00a427284db0a824942239d21908e549462dc85ef03e64734129873aa41348243ef524fa06a18e4822903ca457017c8d851b980be48921c1c383070e0f9a39ec605232d182682086f70c1218143ce879b0fea)) (q (ReplayFast.packedGroup 6 0x437425492f30ce642d482582670c8200fc8c582f5098e03d48e0840b05b92a8e036867d23fa499437592ed21691e2696d826d20321d5486e90e7054241c4033836d0f121f7440a86d921c6199c37290d7219629462b6848508ed1e2691790ca820340640808fd90f122a8c1368a51216a011c0e181bd212a3fdc0a7803525ea486c825833d044e1f3c3d681690a92153c237865121c94bd616492f494a32a8c01c8a5125ee0b24825921b85460a9c90d9094a5ef09b40e181bd212a3fdc2a6913125eb412c153921b8eaa4372898c641230a44c422b4aa380da02fc0568047008a42d482582df059229445cf828325b5294623f90ca8f13432c80c81011fb201b405587890ada15ec5288aa323fa4372551c0bf095212ac85a90d709da132c55151fd85220a1c84a904b22e622063a790e48f1311ec09990d725da12ac0de90cb216a43747fb80690ada00e432f921b23f904063c49019037a3fdc0a78035037a3fdc96d80970156028423d8127016201847748ee71102412c3aa90dd25e6432c0809070a5e719cc32492f1a49a099c122910504854bbe32a82448f131e2497352e387aa0b823c4c1c3006a40640a781270162018484a8881209601143c480ad00e2432c838827725c51e2684a901904da0a641539071072243741b686610f11220601a80bf0446084c14182c9067a0b7c440918fa31e089a976c047094e02b2975c6550485222e0a7888b032948fe0a780b1006a10fc91f87aea5d300f421e814f22ea3f02401c54d1006115a973c1bd1fed4b963d687cea5c719b40e181b7037a425480c866b1fed4b860db9018a5bf070c96ec7552129466e330919aa5b7070c84a52d98cc20a0412644f380ba0a0481e44ed89da168427952d78cda01ac1789248a5ab1ad4375527fa4fe12ec2ce84fea523197c24391b110224624410883d25214b4e17e92d18cee452a942c2fd22f949be937925e8f5f01a43d7478380ca481c452881124021e9c3c19284a59f107c21d52cd8072132c3c5c517103e207489c91890f1545ae032925305e645aa965c32906bd4b2633c8266a58f076c1b252c5858218b2961c5a70b5e1412960c15b00514a8695091b0a54b462495252bf8b5a16dc28052bd85e61b0295dc55b08e14ae62f981f4a56f1a5405a82c48ac709dc2b1527d8a2e49f492f513f8c7202c401c82cd01a644fc8c552b58992460a959c4bb09d14ac689387d2a55f193423852ad904a1ed2955c5cf0abd466e8cd9266a4131bdc90452a9907a4a9e8c491b2a54b20f493252a38d2220da950d1990a2d4a7e0b9815aa4bf00e492f529d8c7a115a429c24f242e11da303c8710fb2181c42952918a2e19fc2639290a5370bbc1265299808e191c23652978d9e11e28e1c2ef23854a56338868ca52700f490652918c5e11b2335c56d0cd54a3e40991e320894a361b69262a51702dc07952898a9a49b2943c2a100e202b2918c67124614a1610e8677249a00a4197815aa03f407c816827b2035486e90d8476a507157c940c5af09d549fe25d84eaa4fb2084402527b8cda09dc335527988da11ac3288560a4ef193492152758ab61ff2939c4bf017949c670c8e1b0b71222e8f1800a8f130854445824f0f121f723c5c78b231549be8949264a337466c932526da4ca18d401e883f24d744e422b5269898e145a933c06305de198412652658c6a19fa931d1b324c3485c917525f8996460a92dc06523c949268d491b2a43f193423652018b4e16bc28051f3898600a28f2d1b30cda0bbc8d451c38206479412651a9902e46763ef824ca03f0a4413b901ea2fb19dc13351278b3a449a8bbc5ed0e5545d63d6800a90a7214c36051278b421402876c5c322e904060938100a06b19e48e1419380d2064a70ec27d235121c6330919c90d318c4924456780d6159a431c75d21d92186222925e90bb016481a485b80ba387241bc445240120d6035921e905b10fc8f9456380d6158a2abc2130aad20ae3ab917690531d648be41d7838e075a0f3c1c903cd07b60e481ec8ecf1d5c3b3422d842608b2113c213044d08ae109822a83b3071c0ec41d5838e0752228c43d08a1114e21e845288b310f422c41eb839207aa0f4c1c903d111de21f8476849b085412648278eae449a3b1c7570ec51d963ab87648fff125c92d47bf8ffe1efa3f9c8370fe51fd641b88348f3b1fd43ce4789905a1e2240ac82d1029206e42d881a8f0f21a43c343c790d20f1a40cc86910312096438882490432174410479f90c61e7a3bfc8610efd166e415859a904b20942cd47f39052166a3c3c8270b350f1e3f983c680171e1c005477f8efe002a3c4c7890015494e0329252a45f01ac91751b9891a46e28edc21b23b508a631d8228a36701ac8d940fb839a03ea3b9c7590ee545c62229170a2c3086c8b0516d888a45b28b3c07522cd056e0e7815a8e071d6c38142c5843e0b12133c21d04cd099610e826483c7072c0f142478436091a122c21b0489090610d82408487086c1214263843a098a235c44508d511c622284708d2f1d7434b47718eb21dc23b7c7590edd0cd6110833483eb07340fa47758eb21dd241dc3fb107511b6222846c88d31114234514d80ee4532911c077244545562229154a22b176c88a525f89be11b2172c53d0ae9065e0cb802885bf0b7c1e682e4a4bb1b3c37551fd892e) (q (ReplayFast.packedGroup 6 0x21c3ca91890ada481a8ddc0931eba04a414980931eba0164865848f0cbe46ea972c7f9085d46a632f848f0062438e31b931e8d870b141f346958d2a0b120cad0e3032a1b0c86e91a91f6a4b94993904b265318dc32d921b25b94866016805924314c9e99387950f22438c0ca80931eba4ca4838932b80ba40da994d3270726210c97290e30d86437432d819524ca19fc85a862f0c661d5402990e5212a0d5c14b8244a64f4b948d48fb5032a024c7ae9325825e022a991c05308dd4c86016865b02624c7e4068086a5cb1b0c86e809325ca3d728d4c6c321ba024c7ae91a925cb123c86552a1a5ca08aa920c4c7231546a68d490caa3ef210c1c9808aa353438c36190dd0cb606540498f5d00be46a40919197005600cc85a91f721ae12d494851a981263d7402f90e30d86437432d81952352013485a8635248146a60498f5d00be438c0ca91a91fb2494c40b879d011211e48fbc6c321ba024c7ae8031006600bc82590b51fee195426f84710ab622028d4c0b301263d7402f90e30d86437432d91a9006600bc85a8ff723ee131c26f90d7026a4a8298ec65b248146a636190dd01263d7402f90e30cb64c72361c0931eba1b0c09a90d7025e3ed498a90b50066432c8d490e30cca017c98ec19524414c6e16787c8a62b191c25293168d87024c7ae90cb091a438c86581950d864b5c83846c3a62a42d487190cb0cca024c7ae86c3032a3ba477380752636412c0189196a637014c979531980a249d298bc04d10c14c5687190cb0cca024c7ae8195262700cc8cb52f385364bca81bc667206d4c460ed813923b14c3e41087988d871b0c7ec530b81263d740158031005e412c7fb92ff854a19248ffc35504891b0e0498f5d0252065487192ff1f6a1b0c0158003006200cc82590b50c9247fc3ca808b08f6127c43090d6a3ff024c7ae812905e601648ff46c5867e4c2a361d0e3032a0bcc0498f5d02520164987879510a21b0c30586c4a5ff024c7ae812921c60bcc02c8195005a02c497f930f8126020c7ae530d8c82462a985c63f04554c263329307890646c2982c665005a04c48cb530382fe0d8a97ec4bd0d2d4b969728168a263153489852f9a54e1e528d4c0931eba46a4241804d21694bde04391a7049906560498f5d25ee4bf486e9303032a3ed402592f8a60711ec13680931eba09e41429071209619cc0efc6490d19065697e90dd0056003413680931eba09e41478285025e41c484a904b0ce6488c027924d20323fdc1b5805b029e02143ca81df032a15b48655301902a46c297fd1ff0f294bf604982931eb94bee332805f005a04c497ad2f523614bde0498f5d25ee4be6142904aa353024c7ae847b0912120c8d452f781263d7497c909525ee09e483852f981260a3c7ae52f784da438c0498f5d05264bdc86e90d70c9219cc292868ca5ef09b40498f5d1dd23b9c09a829321ba1924979824500ae01d41aa90cb1fb23fdc244802f24a64bd68ca8084a5db121c33f52e7a31644a433f52e180c64b3296fd2a720e14b7601b82c923094b6e01e833d04554b36058812723854aa63298244a4d30ca4212838e954716742bc490d880a4462401c17f21f504060cd815a812724348258101219649a486e848b1006024c136829925b641c2401c1430201024e551890d209601144018245080a024a401d269121a412c329880281272a8c88c82e1219649a486e848b01262434825804502024b7483892cd25514b761ea83db00e2098c13383ad071e187c0cc91bca59b09ec1778bb0a4d3024c865890d20960404934847f090a42d486b852122a949a608092a9121a412c15386490126432c080812302863ed4058916b21c619bc3464aa38126432c486904b008a0404091813d0292050c7ec90d71f6a01942428aa321ba0a9c92cc64904852a8e32f91b1259a204485a882124d24552401c88121b9024e0808aa32196496408080a9012611ec486904b008a3ba4773850b095a4bcc3249071048a200c84a827725b7496c9544803a4b242d423d890d209645cc1aa90e51fee18f401e8802a55304f47ec525989524b7c86e521ba2a620fc33f490d820204f448692e0a31f14f492c490d8202050c7ec80610426088c0808fb505be00dc16480b1037a3fdc0a780a503864254141833d121a463a8fec5d524852a8e0a490d68f13153422b4783a55219fa0c9c287092e44c2080c1b7219640640c98fd902023ed4020857b0f061e248388071250e02b486e829d25b91e262b6806100820bbc3368aa321ba47f440b87df0f1147f62b6847714a211fc8d4d0d7216a191c4304aa38cda122c13d91a908ed1e0e80c856d1fb2018423d8aa321ba197c23b88170fbe1e0c838827b25351e0e23d90190ada3f640308aa321ba197c23b880f22721e0c86b84a7216a1ffc9734783954611ec80c856d1fb2142c09686eb0d9602ac3c14aa388f640642b68fd900c212ac86b812d240e205c23c87df0cde1e2483882a10f0701c423c8267037a0b9c3c147898ac64b6a0c9c1011f6a010480c806d0f1202b423d8aa320e2019c865856d0cda11dc407881722721f7c2b1909503823fdc0a7819303ca4734173824d04de47f482590dd22e612a4872929321692a8e865806d0f124a1487181011f6a0104056847b016640647748ee700d215b43328477101e205489c88431546) (ReplayFast.packedGroup 6 0x4f7e0e881cf22be360c01580451a66126c33f88430726022402f8d86a7bb361c240852512814f6e12c82b29053175c204882884830d5c12053d981a207629ebc25307660aca9eac17f0772071211cc68b055e086c01482390c591a8e35186ad0c594f4e539858d14dd4f462248576a79f1934325855ca79b17048888764a797087c10e82fea79314f42af539b86ba4e6a9e3c2bf06094f16222844709d14f0e35586a10c594f0638a871b0c594efe30e86110e4d4ef635884f0a777094c8e882b307b61b6418053b98b864ea29dbc4bb275a13a29dac5c327674ea49d8d1370bed4ebe34084aca75b194498c846f275703ac0f145a98b5e16a42bc52138a3e484a9d4c3f7018e07629d3c5e716f94e968538f51090642e29d1c25306054e860858478a73f103c3b853718bbe4dc29cec17706c94e6e3298246a733095415553978766096415543078bde1422181c30707aa0c0a9cac1110d9e0c129c9c6b109d14e461298390a71f05e42af538d8e1a1c3c682538b8cf209929c4c5c1104d4e1e0b593858a8a056a9c1c40322754e062cf8578a6ff01d4131537d82da05ec014537b898602f29bcc64f048543960ae90e4a6ef0d64391537584a60c029b9c2410ca6193c3ba5371881e44ea415c5c910554dbe12a8028a6db14ac36781110a094dae261810701794da612e91d0a6cf1abc352862ca6cb21bc7ec536387ea1c443b15361845e0cac1af534d881a4d329aec0df26b94d7e117835ea6bb0354014535b86520d8a9acc5a909dd4d5e87f8762a6ab193423753538ac21fb62d784ee8f8b1fb43e2534d8ba64d329a8c65108d94d3e2a0815aa69b1ddc865534b85c24d2616d933f8c9e0912985c3fb0b9a1a643b252ff82ee0d8a93ac22f232a482e3b482dca32b08bc1b050fd8a7a15da57cc82715f143963828362a1af01d401450cb8d6644ea85ac6b501ce0b8284ac0bf0d320b82838c36720970f6c16e501987aa0b727fbc5c50e161d8a7ecc70b107521ae268881b0f75134e435881b09a53ed612982fe9e1f034434e8f0f1ef20a247c64f5d8c920902774c05d091a19b4044919508ed1ece32092dc89cb192426dc045048511ce14192dc83c301643d94195809206240e581e10b71055603990fc8127406426d8fd9032a024c7ae8ee91dce13f427d8155005600c4019802f209642d47fb86490aaa11ba0aac155032a3f6486580931eba13e486b848909ca4d249854155832a3f6480c90cb01263d7427c90d7091213ec27e84e509b611cc9a48ee91dce1e5c3ca913922a646248d991b120e2181410e807505360a7c825909525ba00c4362918504563ed487282c7067a02cc7fb804924ea42d48c584c701f2078488585b902aa00a280cc4e509b611cc9a48fd901263d7423d920b088a432c97f87970f2a454c8c491b32362481c83886050ada087403a829b053e4064825909525ba00c41158fb5067a02cc02690fd1fed4c2e09a8086a5ff136c90584a521ae11ec9a480931eba4b7e09a808aa53b01cc0a8915ea45b1c9c39083292459482e0498f5d216a00cc26d84730d1211ec27293491fb2065477384f909fa13ec86b90cb026a021c8cb87970c0a19b489c91532316115c83884c70996152414d829f1f6a412c84a80b3230a08ac36292db058e0cdc8728ff70e4e01248c081e101f1437696e812f2341139604984e51eb9136e0498f5d09b6139602f90ca89b7432c0498f5d21ba00ac01990b5005e3fdc0168fb5037e4a7482584731fb206540498ee91dce0acc03a80b3088a086c014815502de439c27284db09fa16e286ec0931eba4374247865f24164b7a969c07525a54b7e9a4809301123d7294ec0931eba4374865848f0cbe017c01892de910318dc33f4473a53a024c7ae8473209600c40ca8fd9250a41c402e9349243a220486552dfa6924882440c881253b0654049929d1eb911ce0ca80931eba11cc94ed0cb091e122499f90dc88e7432c0498f5d08e63fdc01781951fb24a14838805d2692495a935c551253911ce23990dd032a49ac0498f5d1fb24a14838805d2692013c97f934b02a222043ca930b0111214e2b4836b10a522060ca8fd9250a4b7a239c4731fee4cbc4404473832a3f64942907101263d7402e934908e50d6e00780b906b60912985c033005a42d47da80b322bd49ae7ec80732196024c7ae930b21ba123c9a58195250a41c493580931eba123c9a4805d06aa11cc7fb526ba69a024c7ae8fd921964c2c86e848f001a0654942907100ba4d24122862f0caa194c85a84b121ca00cc5e180890f2e1c3c935534d832a13e47ec534b832a3f64942907120324d249469094a61706547ec928520e2432c33680732032024c7ae805d0cde192498590950d1a1b6c23d90d7026a3872985cfd900e640640ca928520e2432c0498f5d00ba4d2436d90d7026a4c2a9a4cfd9032a09b4942934920e14a1603a9284a693024c13c8f5c90bb1e543c8885ca68f1e740455345805e12643c453438096090a9a0c33d044d4c8e32a9322a67f1b6c86b533d809e4bfa99dc29b04894ce61f386fb06694cde32a805325e14cd6133910524994cce03b837d24994cc61c98082a65f013c329835d04894cb6026846aa62704a498951bb8c6e4b72873c65500a611c27eccfd9032a46ec86e86d921cd4c9e1648a42a617024c7ae84892616)))) (q (q (ReplayFast.packedGroup 6 0x298c8c593e11a8212542958e44a7c3099c33993dd8a561baa990c2cd1a9204bc42c8e3d04ce19cc73e8e8500be123c318829326422e7c521853b1d0121661788279173108e6027804503a2073c8af802b04da08d411c82cd10b2352409793dd1c7a0bc4333805d27bf0c7c3ea824ca7bb09b40e881cf22be0a5c14d8e5b1d0a196c8f888690fc24c928f8c48f1cf9216616681cb099e18e48f48c0b15c6306442682f11012462c22c81631b9e34e414d849b1bc108e6136868f008a07440e7915f1b0634cc31c80cf1af60a6c6c7865b27bd033e178866700ba216412640a9879e0f8417085b7039e0f5c2d281d10152033c10d822322be4ffc01484f104724f8416691f11b2e360c6c38d7b27ba0c041788d8f054e1a2c699848312c54f862d285b709e20f840e583d71b263b7c7448ea527c20c0472682f112d2034446153e18cca00e4136829905363564766812f0906017c043922b8fc2499211cc3cf07c20b8406781d1039e086c01485a50b6e457c27880a903960f5c4a388bf0472364c76f8e890192132c4418ebd245624dc0a08304a4570bcc0a08dbe84730f3c1f082e10b4a16dc0e881cf019e457c278821b0052088c05483d723e20c049f040cf81520f3c1f082e1039e0f5c0e882391b86251c9f08305060208740148445019e4fe49f2922b1b1e1b946cf53e5839622fc06481411105033e6e181cb117e11146c98e251d12032406784cb11064fac75e8ecd027e4f941428d58a7c316dc2d693e327c213fa9f1c5b70b5a14229f0c1d1039a4bb629581209b87370c9f08d92847302a41e783e105c216dc0e783d70b4a074427784f1088a00a410e830104720b3c49b8dc3280a364a6e1c2c9059a3892167c2cf05e60bbc72842cf8b6e16b42d285b31b520bc46e1423983a20734290812081530f3c1f082e10b6e073c1eb85a503a24f8c97680a905fe08e4167915f27fe13c4a038d7b1ada360c6c3806323ca12042418d8f054e34caa03c2cd280e24da167c3d7079e0f8417093e301520bfc97685b7039e16940e89405059a0b3c49b8029088a13c4a03c947099e38f41778db0a80b35ec6b68d7705de0b2c49b42cf879e0f8417092ed059e147c0e582cd117a251c064852b10fd0b3e05492be84734f8c2db85a504da0b3c9ff93010db613bc11c53ff839e07449ff42cf84da0b3a054d2ed079e0f8417093e30b6e169427c84ef015209b411c82cf9af609bc13d8d7724b2363a11cc1cf03a20b344a393f9099a457c722826f000902a627c81cf03a202a4166894727f21334222915f1c8a3a7401480050cda01ac30c822908da1f2423d82ce815313e40e781d1039a50146bb82cb128e4fe422280290c5618643108627121611b4367823901520482a02cd8709f2362c0e781d1039a086c8af80291b064fe423e892513821b3c3458121015212c2a01c0a90d1612c2a00d1a7010d4ffe121821b27fb185c01453fb883210ba4a3c1cf03a225144a38028a7f34fe426684c91b054fe66c584cf1d014fce9f9826f050a35029f9ce0d04f234f2980d301050e09ec70653019c4209bc72452ed879e0f8417093e3039e074472692ed0052086c712826f26023a24752866d1b26086c71282c91216072c45e80370c324fcc4a2846d019211ec43f9197015235629f9cd930436389416485b70b4a13bc29084f910fe049c6df5301879e0f841708e4d043638941378d93059216dc2d2844b0f6613c43e489450f22132c75e929b9d4a19b4035929aa5db0f3c1f082e127c639346c985b70b4a11142788e891d4a00e4336806b25da3894164864104de251c8c284cb0f923af43c8929ba53613e46df52ed9c9a3a9433684451d1200e430b8243048e09b49768ecd054e35640978483232d4bb61368e4d1d4a01ac33684451d12120431a93f3260201ac33681d1039a1f744219267049a4bb46df82e71d7a4fde09f8120a7e711147448ea5090219f41368e4d00d600e46ac82b3025e0d541ab80871bca3b8c3cb913924d54f8e2db81cf0b4a074410e8029088a185c27893e31b263a24752803927e63894121826d05320a6c6ac8ecd025e126c9fac65f232d4fce2228e890072072c1648947117e132c0648ebd27d64fc636d8ecca7cb11147448641059200e4752890f0542356424193e4a7d7220c75284451d12120414385571282243c3e880a90726356402f8086a7c716942db844509e247c4165863b128e4f8c6c18d87007e4fac6c7865f09024fbe14393eda436155a9f5c5a50b6e111427882cb128e4f8c6c184c927d31b6c6c553e3888a133c26693e31d014f9e36d8e84a7cb017c86e53e3888a1b7474b51f18c2e11140e591f1059a251c45f84cf099a03247408e151cfa220c121829905363524742848f0a7625028f8cd831b0e35dc31c824304da0a6414d8d331b1e00cc24d805f0cbe47c433f522b879e0f841708d930cfa073c0e88d970dd64f7410e922b005209b41438617048635da9eecd971b2618c41e783e105c2073c1eb81d11af60c041788937059635dc8af8d831b0e01ac2408870926f073c0e88937126a00a2915c65b0c62073c0e8821d005211146c18d87090219fc41e918924564f749f0c2cb1aed48ae10e81cf03a248ac13682931a6601140148617048548ae0e881cf22be360c32d821d27be00a430b8d870486120414c922b1a65) (ReplayFast.packedGroup 6 0x1e6427c8821000a386426684890a2d116622c829b053e384222cc0cf0cde04bc16680a9079e0f8417082670de61b2422c47e7899e44fa379d28500f6198e36d83cf07c20b842db85a509de052c00284cd14c51166942866f002a073c0e8915f0c9246ac11c8dad1cb6133c89f847b0d1908e61ee85b30fb61f9a067c0a9002600541e783e105c216dc2d683d70b4a0f742d98863019e0c0411c826d08b20a14149828f108e198c7148ed10de639ba423c3dd0b6635dc6c78d7f0de7192433987db109d198e2d285b7015216b42d9886307c20f5c0678301047209b422c828505260a3c33184f1060a00ac0098015079e0b8409786f3108e133c73e4847859a044453146f38de63a1431c91e9099e120c3cdc84d1012462a379c665087e0b3434786730f36384472d86490c7247a4267862d108e250c379860e8f3719cc1ee85b324461f6c3cd8649109f18b43f3c2410e051e6e2d685b30afe38546fa8e31099e15c46234663802600541ee85b300a635dc7108e110ce6191c3ed862d0e0647ac23d84a51c324bec0024459847209b41f083d7019e0c042d285ad0b6e16cc43180a9002600541ee84590cc6112c1918287050635546a286730c8e1f6c316870323d6129427f466388b234cc05480cf04721e6c34782e710b2352222cc3e107ae033c182813d015201146e185a50b6e011c27883cf07c20b841eb80cf060208e43cd81cb0b5a16cc22c83231b060a1c1418e851cb6493c9118e931bfa15e42b78ae5188e0324533445987c20f5c06780a9008a370c2d285b7008e13c4021868f04720c04173802b079e0b842d685b308b235dc8f4884710a21b04332927088b309b41e785a507ba16cc143828308b2133c9fc8d8f1ae212ac33991eb1b3215841b385510686306a22cc6390d1e072c571869f108e2134427885110121e343608459045a19643318163249a374c1bf8dee8f37357442b8283038639ba11cc0cf015200ac11c879b06460b2c31d91850f9221443f38d5d008e3a323f3c2e70d1e1b043328d4d008e39f23cdc3cf07c20b8417385b70b4a112c278879b10ae1a3c3f38d3310b347a4423885124aa35323f3c5a50b6e112c27880451b861f9c6bb48579aba0114714479b8c7200ac16591850f921f34428884b0f36365c6ae87e7899e027c5d0479b8d1e1b048f493f686470c8c02980471a790c8e6a480451c2908e606782e7015200ac1918dc3047218ec8c287c90f9a21443f2831f05ce04bc6cb868f27ee1b02191c0cf05ce02a40e781d122be0c8c0978d9710b21a3c6c3866500be1b048d8881510ad0c8e02781d1039e457c173802b06461f9c3cd88599b06120c6c347e783a2073c8af80870f2e1e6489c87e5063e0b343f1cd831ae218e49a2432383a2073c8af805f1b0e3aa4166831f0fc6140c8f48e7c847300ac2db85ad0b4a16cc6e18d77025e0c7c3f3839325d9033e06782390646371c42c8d3d025e0f3c1f082e1015237a46e181d1039a4cac3cc87e510424ffc6d3812102820014266849f0a2d4cae097802b0b6e16b42d285b325db020c02f92709b8f34f413693f30526099c3398e20864708e4067832304da4fcc142828704ce19cc6aa43238c76216411c83cf07c20b8405480cf1bd21a3c6e181d1039a08a43e6884b0fca1a7c9ff84cd064635449768d36864721641e783e105c202a40678de91b8608a43e687e527fe04bc19185b70b5a13fc0e881cd25da10b40e581cd0a5608443008dc690b308e41e783e105c202a40678de91b8616942d685b70b66218c0158d771a6618ec14291850f921e4442c93dd265635ea9eec68f1aee18ec0158285230a454c41f87c90426004c00a93dd1b1e19cc14f93e11b0610f49fb860f0de61a1c31653f78cca361a9f0cd7f1aee0f3c1ee80511ae20d7c19e8c1ea7bb196c33f848f1b0d21661e783e105c207440e68859173235ec17982671ada19cc9ee812084730f3c1f082e10152033c6f48dc327c235dc9fb826d050e09bc6c782391af54fde31d80470d1e00ac8c287cd10961a7c9fc93e51ada0bcc04f8b98a7cb07440e693f6a7c316942db80a9008e13c41e783e105c2033c6f4868f1b8607440e693e127ca18ec11487cd10961f948f4869f27f24ffc9fb8db0a7ff0bcc093831ea7cb011c0e881cd1c2a133c6058ba105e6026c0908da6a7c3011c13693e51c2a133c60582f1062238349f08a62a7cb09b4023828704de4f942678e85047238f29f2cc0b06224c8604c8a629bd3370c2db85a51b2e38a46f493e51aba011c2788e8d099e2e84143826f26414f966f48d97005604bc1428a4304521f343e887a127c94fae2678ba0a7cb0e4c6cb812f27ca05040f08dc0a7cb4f946cb4de98c76365c015826d04521f441c988091bd2011c6ae812f27d54f9676084cd27c94fae136808300be3aa29f2c0d3000e020a6f4cd9700563a34267918b1bd2027c6ae4de989063aa2067c0a9079e0f8417085b7039e072c2d285b303a2457c022804f09e2033c7468d971aba37a426782cd15c64f9411a8c1902c6157c62253e5974209e414993219ca23b4411cc67304cd033e2d285b703a2073c8af84f10152011401583cf07c20b8434782392642360c6998639019e35ec13386731b0e363c241805f05264c72067c279019d4c861669321099e18e48f48c0b1742213417883111012)) (q (ReplayFast.packedGroup 6 0x357436a8d68845b001c3aa874f0e9208b40e881cf22be0a4c1288d9f048238d2128c1d1039e457c14986d50dc60944311808b264a04d46c546238cb616dc2d685a50b660e4c421867f0c6e35dc002930524e109461498d97048238a2116c5a50b66396c7478e97045a3a4a0dac00708961d543a7874904a20a4c0da42518b4a16cc6a28d611ad23594116c64b24221bdc3b493770abd06d60038755045a06d489c883f04a2499230dc61b0cee19d472b461b9de619e47284251800e1d5411681b5227220fc7fe87490e9e112c2d285b30cbe1984128855d0b5a16cc7588e410dee40d2128c0070c361b54128422d80661d243a786350f2e44e422b85492456197c116461b9de63bdc9088eee88b3017c23b4251a64a367a0dac29300661ffc0da8d7f025e021c02f8e5e836b4c946b881b50112016c6ba42398d2246aa116ceb11d6a484475642278ada272a0c9c4dd08d9033e0a491088153017c1448088814709f4044409d8c361afa003c0a900560f3c1f082e10b6e16940038d93014613c474480cf1ab201140218dc31c4a3794113809d045a3af42558ecd0a9a064a116c1330996298a113cea5044e36fc1168ebd099611f461d422d839604fc23f8a6115c2032461d42279d4a049c113847f02922982113c0fd257d033e00383cf07c20b8405480a31d120054009802b1b26033c766849b052604bc11391971d49089e32f8ea4819f3a241138e250472033c11642398c9216dc1f083d704da09e41478e4d1cd619cc13382390c5a1a5c9428f76845b3a241138e250c9201ec116879523123a948d98e4d053619cc3468eeb0dca12ba116c12f010e017c7524227850a1ecc3e88393264a033e2418ea48147364c0158053008e01446e18e251ab23794142812f0146033c01584591d49033e6c982850f2e1e548a99189230a46ec9a086050c7e3b347358ee31d4a017c24691b9173e11dc77383b30ad20942051c0471ab204bc0298e25050a00ac231846101061e5c3ca915323124614113863f066e3b8c75291b90e4e1bdc773408388f6022a003c0a9079e0f8417085b70b4a033c0038083059a08b402384f10f9a0274051880d0646188c74093f90266298a311c4ab1d0a188c73e480d859a133c5318ba106221b3c60547cd8b66169402380430abe16dc278804501060b343e684cf188a20344278dda901b072c57183cf07ba058c60c87e383860d7a3e6c047059a0c8c3e68e8127f204cc99047cd9cfa4f9c311c63b050e197c2458846845b0f3c1f082e10152033c003808300561f8c4068d4d0c46133c1918d490c76014469c822d22a620fc36d8d55050e197c245867e8c47001c06780a9079e0f8417080830fc620346a682cd0056213c1918d4900a234e411687cd0f42188c069c0b1024e034a427c5b70b4a112c23f84f11875203605480cf000e0f3c1f082e101061f8c2db85a5109e112c26784f11019213e23d83231a9218ec2528d551a9a0a1c32f8847a43608a2406c47b0152033c00383cf07c20b8404187e3059a13e469b81270fce203453147e3859a0f3c1f082e10b6e16942778d51099a04cc53187e3101a112c37984b6901b35242308c45041a163c62447e3987612146a646f38db235a2311c4f91a6d08b631d8223059a08a4116826d27e60a1c1a186771aaa47ac6b04083805616dc2d28d33008e011402184f11b06370c6bb80831b1e1b6c9fc8d711b0616942d9855f0a9a3112041c639050e155c8a9883f1b0e120432f867e800f001c6c38007019e02a401580831ada04a44268d8f0cde188c379848927d11bce015812900be021c3cb913922a61f8c6bb863b0de51f8e0e781d122be013c3f146239b1e02a40098015079e0f8417083d704da09e4142828f1af635dc42382670c92188c7bb40838056020c4268d8f09f2362c244880d04da09e49428d7a901b017c04391970f2e181433691531af64a1414d86f39b8646146bb4083826a13e46c54007819e02a4015812f000e020c379880d109a13e46dd484d80be18c4149848f0cbe4c7a406c05f025e00ac406884d1d0a014c710828504524cc43e8484d825e120c3f3480d8c620a4c247865f101a4862379c02b1d420a4c379879709f207846da46f38c6216dc0e785ad0b4a16cc0e8913922a608a4938915f1cfa133c24d918a8cc7469c90c408381061bcc04185b70b4a13bc00380a9079e0f841708e9d059a01ec4268c3b0cc612c2426c4a11d41198e0298e191d420a14120d1bb0fa20e4c99240838b6e16942778007059a02a41e783e105c2313402f812f099a4fe475c8053052646a40024007825e02a401582410c760a1496e87d10726198c22c82850c764b743e883930f9a1e8409782cd0056020c00380d30de7133474e46638db6033a22cc05f0105090606782cd01520f3c1f082e10b6e073c2d281d104821bcc8af8235054a13c44278c19079e0f5c36c843b185e0e9473c424188b2033c37982cd019e02a41e783e105c216dc0e785a50b6607448af804f0c9213c4331884d0482159442b82791c7a373c72984cf0aa2311242bcba1109f1b6c9fc484d859a38e472d827927d5198e166828f1099116616680cf079e0f8417085b7039e16940e88459051e198c379915f09e221365d086d9099e3a5a379c6d91c69198e22c80cf025e0b3403d80a90536198c147812f2656) (q (ReplayFast.packedGroup 6 0x218e69b80751a8209ec02b8d4d0cda4f7a18fc1cb039a218a0b3c0751a8209ec02b8d4d0cda09343ec87e5094235640068167063d218e3008210827f04fc6a647e3871609dc1b68bac8f5745d40b44567a4b24fcc5cc44a1859a0c7a0b3c2c7094104fe07e85b70b5a1404067813f1a8201dc69d856d0b5a16cc2bb8d3301820f841e7816705e6357436b82e11ab20b342958a6682cf033c09f8d4100ee34ec2d685b30aee03f41f083d702ce0c1436b856d1a6603041f083cf05c235641668a670db614ec6aa848b187d128616493791a79059e2d680fd0b6e142406780771a7615b42d685b30aee030453a86db1aaa122c2938c78827f03f4067824900f204fc13b81b91a8904fe067866d1a6602c406080572385030609f80c1024e04a469940c1827e033c0608d331ada01d40398d871af635d413c81671afe12342b341678186057e2b68ee8818700bc0df8d70818304fc0978d37025e04fc0678d4d00ea35043368215087e01cc69d81331aa2015c00683e1079e072c2d685b30ada15dc0af81bf1a72053c01a84a10fc61f5c3ee87ab0f0a205406080c308ee059c572847b08fe152417093551a911f8e81b87d589f23572250c13f1a82033c00683e1079e09b49f9827b1aaa4964191c6e105c1057e097813f1a7615b46a0866d02663544067805707c20f3c0e583d707ba35141c5836d0ac62c043ee80c7019220546128cc708ee0b8423f84dd1a9104fe067806f00e201b409f815f0ada070c0de8323024e36b46d4927b1b450c8e6bf8d7b24f635c20afcd87024e36d209fcd75024e3692067c94302be033c0038193015604fa067c0cf0a3e250a067c943000e057c0678193013e04fa167c323092e0b3a191ce7d09163a12167c47f1d41033e00389430dc212840e881cf064600a4003815f1286064c09f80cf0dae1b8c16782990faa0b2471a47d5839622fc4a380c90292220a167c3e103960f5c18093e5059e230c49b80d112d1033e25081d1039e0c8c014800702be250c0c9813f04da16dc1f083cf0b5a0f5c16382db05321f540678e7d1c7a197c0358e57032638f427c92cd1b611f567248ea10cda01ac3ea84f9259a36ea3eac5b707c216b41eb8e56819f0f841eb80cf06024f941678963090239046da8ea924ce1f549ff40cf89f2033c2408e411b6a198497040cf839e072c0e888cd1382032406744a1800e057c4a18193027e09b46c381931b061b5c6cb86e10cca363c24086350cfe20f48c487af036e35d2191c00702be250c1f083cf03960f5c10d821d05b61b5c371830127ca0b3c49b88c112ce03446cf41938c9a011c2538192827f218c4a1815f07c20f3c1eb813f0436087416d930112160c8c16484a127ca13e418044a1843a35ec1eb93cb1ada0bbc4884323839622e410d8d7701a2031c491852110f504fe48783cf07c2057c250804505b604fc4a18323008600ac0e581490fc635c46eb82c9045a125c5218acb0fa20324404930c8fc716cc2d280430abe01143f18dc7092e15340508be28fc70f3c0e583dd17462b2c0b187e317350c8e021804500f6072c2d285b3064635dc6e581490abe15345d18ad5018e293a487c15f0942011409f8291050e070c70844a1827e057c0e781d10052128414885ad0b4a16cc0de81b70386157c6e985771bf2396c72f854d0ada27ca250c94302be12840a4887c8943250c0af81231cf104fe0af84a11bde04fa250c8631b1e0f841e7821b0026087416d8e2126020b24487413f827e12844a1413f90c63a146c7894302be072c2d285b31c6204fc7378ea11d2606f42af8de108fe153456a8be30192146c5f54e9390c6363c0af83e1039e0f3c0e8887d0052011416d93271c4138c61f083d7060a38c2737c94302be04fc7378e798a4a02b2737c15f10c6011471082830386399a718c94302be16dc2d68e3090c7218c4a14e57860238c69f285089bfb197c9324dc79b8e360a6facdbb05de39226f7c1cf03a2111402380289bd31b3c1804dc7859238524a1c5b70b5a14040af81d10b6e16b40e6813d128535a610d80450051250e09086cf09fd243e0e781d11216243c01447cd8d9e048239ec3b90555114e043879722721cf48c541b58da63bbc9188ef282bf250c00381b502be16dc2d686d309fd057e2db81cf039616940e88d8f1aaa3ae4750802d0f9a122421f805f1b8e35a41648e210436457c27584b11d0a2c4c4de89c1018a00a40278de1249644e43c2815f08a535a66c78d551d723a843e68dc700be122401685b7039e072c2d281d11ad2388410d915f09d612c47428b1318762704014804f0476378464e8163010a467c2294d6980be12240168d689b8f017c244802d039e07442658e8522be38846b4c2850e7a437260dc1a70389306636f8d6894c3021c8d39036928706d44318d551b1e04bc01684a11da2073c0e88ea10cca250c7688ea10cca3554097802d1d0a120c5304ae3851e399a530c05f25e9250e8af8e21050a12348cb48638dc2001a42cc02d0066360a42bc665232d128636b8006836b215c0da84a11aa2121c6a644a18942123c74e4857836a128c00386e31ad1213e24d91f0908f39f43d98e14901b4fd473e47cd826a04bc6c547b380be46a2311c5b70b5a13fa128c06b10e108b614391ba836b001c0e781d1036a08b46998d4922be34f414393290483) (ReplayFast.packedGroup 6 0x1fc0f08d591b2600d44224125824a04c404a818b01fa063c03c8130824b04ac75e81251ab2198c0a4888b831e3a940c58e4d0b5a0f5c1ee85b3038615dc735838b0ada0db45434663826204946ac8ea5087e063c7268215044e3a2402b812b1d7a048c0f08d930162070c0de8e6b1bca15b41b6888a824b089c744812b1d7a198c091812503c2364a331c0fd031e39341138e89026200340958ebd07c20f3c1eb82ff04f20bbc522814705c24bac6e18b98831f0504098807102bf3a942468d588283089c7448131001a04ac75e83e1079e07345338a9b1ab2050403a80771b7e3a94702815f0246051c1708d93005a486405887970f2a46243318255031e2d6c5a7830b04162dc2331cb9f25d6370a0c7c43f00ae063c3c2860d232d063e0c7920682bf04c40a08ea5087e01dc70280751b7e2a6c6ac8a67044e3a2402b812b1d7a07340f08d93005a049490c80b114722244525879704b21e140c68a8282832a6c6ac82271d1204c40958ebd0cc636fc0a081e11b2600b40af46639c9a2a6c6ac8a67044e3a240958ebd1d4a19b433181e11b2600b409291968cc704ac75e81471b26198c42d4a9b94ce0734098805702563af42d685b300da01c403781491b7e39347528e050aee19b42b687af16fe2a6c40b80ff2339299e1138e890262015c0958ebd14ce3564036807100de05246df8e4d1d4a38140f081bd042a19b46c9923f1bc9299e1498ecd044e3a24098800d02563af498a826d07c20f3c170828524b23892113c13100ae00341138a6700ea01c46df8d5902522b541498285051e3b347128e6b0c9230fc99d4ad58262299c0388d59006601d46df81291d4a089c02b812b1d7a021c3ca918924a63b7c56a865f27e12b560988a671d4a01d46df822700e24c4c6ac4a67844e04c45338d590066057e7268d591d4a09e402b866d02be38140398dbf0252500442d4a679c9a089c09883e10b5a0f5c2d9806d00de36fc17f8ea51c0a15dc177856d18f121160de8de4844f11fc7524131800e04ac75e814702623a920f0c04d09be46fa098c1311d9a04ac75e86c509be3a24240812b1d7a1b1426f8e89098e04c476683e1079e072c2d685b303a207846ac804101e206dc16e8e050aee089c69941e18c6a197c01981e123151b161f083cf0396074407980f700960b720f0c05f1002077e8c49306826304ac75e800703be356409886c483bf04ac75e8007262a3a240e6803303c2077c726805d04f23a94241866d23662cf48cb881702461f7c12682e701fe47346df41df83c219cc10e812b1d7a001c98a8e891d4a120c0a38845050a077c712484587c2073c1e781cb03a22484014804b05ba147c07b41e182563af400393151d1200cc13688451bca299c712864115aa393414f8e6b25b61f243e89189072607846df84f91d4a3b7c02f930895ab0f8400383cf14ce0b74712826d02563af402e8ad510021e4481b929b1dbd2b560958ebd262a3a2401981cb1d4a120c3369197261a048c26380f694cf09b40958ebd262a3a240198a66908b09b40958ebd262a3a2401983e1079e012442282dd14cf0a6c726805d1d4a120c92b484583960744078852101f11b160a28041015904c61f083cf0396074415380cf05ba051402080f0825704ac0988d9314ce142c1f083cf05ba050c612412b9a7636fc6ac80590256299c7128031050a2b5404388450f2e1e54735915323121b147718ea5232e494c90386691dbe15a49048ee6908b3a945338e2500620a1469d8dbf025601640438795231247948cb92071c9a19a42b488451dcd35b616e8c249ad3190401f8d61a342461269dca670262364c28583e1079e0b7409c8c258b6e072c2d281d101ee03c402684e894cf04c46c9850b0b6e073c2d281d10096299c7268d3b1ac2457c74484e9237e3a940918c25026e356401991b69ac3142c2db85ad0a0201b46ac8a671c9a3a9469d813504f248a26aec0fd0a0134ee2428ea494cf142c2db85ad14ce01d42804c3f80664cf41ab8de51dc6491c9354ae5852a022a533c50b0b6e16b428081311b260744025850b0b4a16dc0e7915f09d204e48df4131817e30fc6df8ae51a76299c6ac8279026134ee7268075019d2b965338ad51ab104c65338d5900ba00b40988ae5010d299e61f8dbf017e299a699c1cf03a235a261fc0fd184b142c95f4c1986aa1582572c795231246cc7524ad589123a92533c06d000d25a69758e24928f18c4140867e92873aa4703815f1ca124de2e683fb0ec9243e87c842e9183072c0e6821090c709e41498e48906f023c37947e5876e10ea3eac42d04211bce085814a8acf022c3f0886882cf1224982413f8182033c02b800d07c20f3c699813f1a6e01d40b387d505c2356416686f31a820f841eb8d5d06020bc42b3826d04591f5660c81668f0716dc2d684a18da61b8427f422d85e240fc81b4167819e04fc69b8d4d00ea350433680731a7634cc060801b1aaa09ec0b382f11aba08b46a88487106a49bc6b28d490cea128434888371ac218cc3c144a19a9a35541168d51090e34cc2db83e1079e16941708d5909de0b3426684b5187508b6067813f1a6e01d46a080c11a66059c17887d482cf34dc03a8d5502ce0acc69b816700ea350413d80571a9a19b412687d90fca12846ac87d722a608b469e864f001a218c16383b9048d))))) (q (q (q (ReplayFast.packedGroup 6 0x183426380e1102244e43cf8e7d0cc6385409a87b2906b012c006807b010a16dc2d685a50b660b1c06f881122a6155c93887a5025204d46d384f908e9204631b8797101e021c0948135240a36d427c8e9c8c6f07440e6805f00ba01647208db505fa0482306c04b0092013404281cb01ee048c306879701151836042884722a644e404280070c6a115c2a487a51bb63864935822b1d5a0cdc325808b0e4e0e4c37b88431d62197493246078f1a155a128c0c304a2048c0428007039604d4303805f0cbe183476084e3012203dc015804b058e38a498d85568c1b197c04280070396183433191bf01ee00ac026804b058e385431b93ec8c1b197c02f8085242a3ff2303c085000e072c7548e9d09c602440f080f70056012c73e82c71c323ff48ab855684a3030c0428607043a09443d28ea90cb618343d3d1f71ff918360428007039e074473e8445009a00a4306805721c51e9604293f48cc7138c2738e8084a308740428007039e0744000802b000600cc018802f0f4a18348b5866300ea00a422288471bae0b649cd82511d1d18362db81cb0b5a16942d981d124e2183473e47a583960744746860d1c51198e0e581d11b62369c306c4e705b203e2303c60d0cc2030c04286071d52198c01591968cc7181c02e8085000e072c0e8862309c6024407c813b05b23704714803110ba021a303c66100ba02141788607206d1836061807b010a001c7208e5100be1ecc706864f02820b6402582b3048e0d5c72982518c664c72061c085019e030402b860d00ea01cc06186630f4e09446bd8e411bee00b432f80870f2a46243d74251810a033c30680750186198c3d3807300ae0304330881110b200b40178d871aea1e946cb8d7104a238743198d7f10aa3662408c0cf00ae030404280870f2a1e4496c82f1019e021403a807312851e9e06780570182363c7248ed1005a29823d2cd8f1aea35ec6ce848f1069030e00386d5019e1834039807500ae030475a87a5005a363c6ba8d7b091e197c70e80c31afd1e9606080cf0c1a01d400386d51d6a1e9424691b71c911e9632f848f018202148cb479f8c6a462a3ccd2a31da9198e24684a31d4118369f192bf0c131b5c0034343a2821d92113c4dd22a904ae72282ef1b710216003826d0f0604ac1138141019e218c03a8084844f0a4c1428e20810b04ac2db85ad010a1422095c783025609b409f8d5502820a1c69e40858d221e0c13683dd0b66218c33b81b526660a4c1428ea11b763804710843f00be04a43278141019e363c00e800d005a02c48d5824504860d541ab82c71bc21c0c0a7923d05ce040c3d287a70f3e1e14408879901a618349838085098e3a1423d9154836b0a4c5714141809605020c7c74f1c59050632782d9048504ae0db81bd028204aa0afc6710c11050609881c304da05040da84a902be01c41138071006f072c0e880cf006e46fa0afc5ad0b6615dc0c782770b6616942af81cf03a2373c720815f1c7906d613681c3026205042d683d707ba16cc0ef9287015a0e2c0368577031e09dc720856d1b52190c13683e1079e0f5c1ee82ff05063834122824306c60b6438280c1150e29d41b882f30369063e13b8df68283063c0a0928700e2089e0a180ce828338e40a081df8286023c067418f9ba637e40e785ad0b4a16cc0e884a90abe396c2bb8e5f02bf15342b689f313de025c01441419bf2019c10a8dd30b5a16cc056806d1b5a15dc72f856d0cda05040c9807d1cc635fc242923e8283374c2d285b30abe396c2a6847f1a0504ae0958131801a0104067412b8262070c733826d025609dc7244131838609b4095829104f638e2095c21d00e237bc06781430122049625680ac8123138c8df40378d6a03c2003c03702563af40928d591d4a12ac766865f08f6001c40091890f5e38143aa81bb1cd5001e01b812b1d7a04946ac84ab1d9a024474480071c4a190401f847b0f1237940e08130824b3a9402f80911d12001c712803f006e11ec2d685b3024a15dc0a082850111050601b807b012212cc7528e8908f61e5c3ca9139231248cc8dc8ee324623b9a092c03700f602442598125000e389413982891c9a488c73541259d4a017c0488e89000e3894320803f006e11ec0d88de50f12467c81e4007824a00340258006824b0244744803708f604ac75e81251d9a12ac6ac8ea50066017c0a0815f265e09b414d818f0111057e0958ebd006e049476684ab1ab23a9402f847b1bca057c136829b207a063e97c8e4c82bf0494766812b1d7a050404885b30b4a157c32483cf048a0d5c735874d1dce1bdc39086e5227505060958ebd006e049476684ab1ab23a9402f80911d1200cc23d81cb03a23b8c919880b0f3a0214091852f01e60302092c1250e9e3b8a092c1251ab245cc098c7551cd5049675282930cbe017c0488e89006600dc23d921d00be02440ef8e88812304ac75e80911b26051c0f0409182563af401b84a71ab21294766829302563af401b84a71ab200b4752805f094a3b3432f847b244100de0988141006e36fc036815e80ff18fc1a192a0806f050409880371c0a01bc0af4037844e3a24098800d02563af409280371ab200c40168e251b2619544304037824a089c7448131001a04ac75e83e1079e01fc04881451b260b8401b896880ff04944458141044e3a240958ebd0246) (ReplayFast.packedGroup 6 0x4b141f34b6d883210545b64e6386260c646084e45882e391272fc0750fb5396e03a924c9caf0c6c18c8ba49ca731c41888bda9ca308bc1574e4d837e0d9a724d17f239a4432722c41518d1390619683e69c7b11142564db19b620d9a71cc3e722360af43164e3583724ae2718c44709fd38562028e149c5b01342384e2986360c4c5dc46fd8dfa18b2712c45b09d1388605c82c49c3b08ec16f4e1988b609a270ac2dd06930d241f34e11830a078a703c25301560aca702c2bd25f9380628d84ec9bf310548884df78f0210ba6fac83b02ba1c141344de5863230726f0c68b0dd5376e2f481ec9baf146c9214dd3881603bc1704dcf881603bc88c4dcb884e0f9a6e3c22f10aa0d7a6d2c68b1b49370e0c88dc18bd207aa6dfc5af09d136ee11b82b49b7317349d44db586360c4c18c8c011916316c11782b921e536c61ed82e29b5b076c1af4da98d8e1b2c3164da78a4a1bba6d2c0ab1b4708bc15a4d9d8bde14126ccc405047a365e15c82dc9b271b24366862c9b1f0c6c600435b83a20d6a6c3c28521b9114e2408452810b0a6404249478cc2251a6bfc3f12799028e02e80a2815312340544d7b892649ba6bbc493233525a63288968912312ec4484d75812a4e5a6b8c53d271d1f9e09387e69ad3176c9de4d59880e4bfa6a8c405232913ce25184f29a9b00ec9a04d49850e4ca2528c06914a11ece14687b28f1300f43c44a9b87ee2a6a51cc5ed147135062f687aa906b0fec41a480d8ba2203269ec03f261934ee2e293629a7312649194d378c924cea699c27b24cd250e2f989428c0f193c303413f8ca204fa61fc05325d52d6e2ef939e89cb0a9c2724ae389524a6256ac05323b52a6e2e593d8950f172c217910f27b12a0e0c181e294eb0fec2e687b710ce075c872883a94cf10240bf871d06c5298612991d0947312ec28e850492d311a42ee93ac8c1b172c30649438852047c0fa4891a4ee13aa445c8630c5a1d6c196910290e30cac427486384ae1b34892486186be217636f88548f57174428e860281630f2416e4035816200d43d5485b884a3ed242cc19f084e0e2a42ac3db079608bc16e484f86020c1405990d6908f10148258360908b0fc47fb48358b9a0762416c6b505c120462b58fbc901b12ec28e84ee8f4b07643ccc7bf10de1d923cbc07523911e0e35e87728cc71e4c0f646238a3e490a306c0c903b118261af81712379181e02582d9048d1816325823888a700cc1bcc6350cbe02243cb87952272462422b858508b10dde09c91f885fb0de41e18376827f014495d40918baa12ec8c7408580e219e499b4059839e074402c40578a361caa01bc073035d001e303803700ae0bf46a880911a6e04fc04280071aaa12746a684b500ca197c03e91b1254a352217ec0910c124f8a120c4972511077e31a849710e1024602b8037027e001c0ef800d048204ec048424180ae00dc0ef8d4d00ea350404280071aa2121496b824083bf015c01b813f010a07340ef91cd05ce18146a882fd1a823534242845285fb18140ef82fd0c4518160ef8057006e04fc04280070396138c04881e101ee00ac024804b1a9a35241638d391a7a11fc89841df80ae00dc09c813e82630eec155412b82563a742488e7c825711fc2428e80806f077c0038131006e025c0428605019e03041eb807107c201b417f86630c1a001c6fa812b012a292a095c2cf032612740954663812a2912306c605019e001c369860c8c7f070c15646058262181231bc1b70af11816302800688a701ac229461b807e19048c2460d8b6e16b403685088c0f1e0c00346058396074407884a18d6a03ca02bc0070b6e16b4250805685fb07440e682fd00ea048223ac01d2369030e06191ef0fa1114e33692488187190496d4057800e030c02b847b00fa213c02b80c3000e11ec03e8e8509063a8202cc21b009600a202bc0590186015c7428033010a001c0e581d11d42017c3028e2105b2012c07c8475098e114a302c05f00ae3a140198085000e072c3208605009237843038123026a04a475c8dbb09c613e407b8ed1058e199498d91848c0f190402f8033010a021c3cb91390f11181602b8e850c8200cc04280070396074423a80871ad21e5c1639139248203e223ac123026a024475c4057810a001c0e781cb03a2111402684e700fa03e48df82c705b2048c710803108ea392410e80291d42015c03a8077010e36ec70087970f2a454c8c4918524a620b431f8ed11db2186c3cc44758062048c03d805d010e1e5c3ca91530f224614302885b1b7604ec25a4251a68e202a0c7c6610cfd0166061807b010a001c1288059005600cc018802f031e142c09a847509ce211c6eb864f05b2091c9cd83551d1e1d4472d44758396074407c82d9102238520c7c0070396074433180f905b238546e5864d08e2156c0c7405980f6021400381cb03a2183431b8059024603cc04880f1101a0b1c16c880b0c0e11d202cc6370c1a1e9402c480d898e1e7c3314059810a001c0e581d11d3a138c048813b01f236d416382d900b2386404387cb0aad18de3068085026a20343cb808700ae017c02c8637027236d2406c135010a001c2db81cb0b5a16942d981d12272454c41a880d2306131c07c82c705b2155c3d29270906b142c03d8007102312d403e480d810a2032306c007010a0034026804b106a)) (q (ReplayFast.packedGroup 6 0xedc42e81711a622154993821d040a236444549b1837a0ad2445c2b9080a08bc16e8699000e222a42ac85d02e2215412f825d043a366450b92e10eb61d7431641b5836a35541488d4490ab21740b8820503fa0ae469886cf238e39bc07e8679172a3344599841b07f621548e887c30f7e079c0f6886f031606442f18fd91a5a480c69448618b6616b42bb485d82e21b3c892485587f646a2408c329071505c6509881118e20c44509881102e20ee45ed4811876e05c23d2c0bf25e918261fd85cd0f4917164378766894335ac0948dc883bb128416d4171942610140918171136626c40ee8e53045e2044194825904b60d7c30485c5042118260c086088b8b101419481cd233a35441178a13136226cc2e2819f056a4ca41c74811942605c40ee8e53045e26c44d984050246204410881d302ee39241af82b5065a215433993669023284c0b881dd1ca608bc2e292b88ec306dc15541dd942605c44d889b30246077411782ab250e171410880950c1308bc20286088b8b08bc5098d31080a06f40fb835f236a2c320eeca131ca605c669884050876218498f822f264e07f4408832904b235441af870510ba072c97681db030a07740b8910d05be0f8c8de8699242225c447f910b13ee0e3c07f85e30b8a062c0f487c10ec12176202832906be23640d8817b02fe05b41c791bd24220b72408c22f080a10ec72482b50ce6452c03a8077102221741af81db0dbe0b7a42ec22f1c92217415a4811845e10140919197158a2c0c7dd8d5106be4c340bf87210dee20427ddc00d002e0f6c1968855221a190c07986a908e93926117821d080a048c94d8071250e452c724861f1f761826952910d07b618227ddd197158a2c0c0db88118af62cb40c888111f754ae615a86732572452a9a0cd470522355a99dc59d0b4214228f9d1f30a114cde37293318db211e2986c40526194ae603a92b8a6571c841b04861880a10ec98f822f0556218415653298dee19143165327845e10141fd91b51aa20d7c382815d1076448488051b58b9a0fec1ed8855221a1a648da4861845e10140de8860a64345fc8e682e0a63f322c1888c00a63b17bc27f531b87b60b6a943c22f080a010c0209286a4cf499c79b53138bde3452986c23d0c8a0d82984c67900ea099a983c6710e714c161fd91010f7e4d92980c06d015a003c09052ff812206ba97dc15d03894be682d8f370512409a97ac78f10694ae603b92b8a5db101411d818106bd4a9607492a4a12b0fec84a52eb80820b6a970c123220a44c40e88007018200a434c80ed0d894b76039917ea5b739bc96cc67306014b4603892c8a59b0c1417f8677258b01c492652bb837a0d7a952c40503b60364750835ea5471084367914491173664352888aa5430ad4156929b80e2472294cc07125a141f62a5907ca2930ae48a44d998d5e36628a4c42922914a2607482daa50f44341ed835e9c231764708527b8b9213343b2527781de1774921526fa40215da935d38b04c601dc2bd52679e5609d47ad5257884a0ae4202822f0756094c16e91250da60ab292ac5d526a5494e2ea90fa82a30cac0a8835ea4970fc43b15247a48e0d7a914c2570d0648a4181524985721024359877506ae0b728a4c6cf2291491e3598854a48305fc1b2523f845e0b7a919c6b505bd1b46368903b08f148ae3ba9221278148a68f682b2a4430b047524d159a2a15da3b5c76b22164f0290ec23506bd486e11a8364a433094c42c4db58616316a509ca1323de34c43598db4a42b05ec1af47738d621dca6c7c3ef0c19284e50983b91b1d47e60d781c4a3ef06dc9eb51f1834a15ea438c3d307b621c28f2c5f30d9e4792509ca1323df0c6462d51eba78e00a28f2c11f2425476e1108ea0a3a320d430680bf1a3e1ad448651c381fa0c124a1c1a1128546ee2679074a36b02fc3d251a990ce1edc2e688350eca02fc34c890ca34316749ac4a13833a10148d081cb02ee284c50b831b1b6a300435286af045e222c8d3c3d306bd46861f88b330b9a36d434c86b50eca347c436878f0c19425643387b7080a173453a88350eca0f6c84a519f82ee39f28cec75d057a0f9a0cec3131915065e0ce8196a33701b40564e7d81de39f28cbcac501fe2bd28cac32d06bd3b8e08d8ee2a30708bc15651758a7a477a8b5c1230421455e2e68764a27f10740f6503b823a40ea898c1cf0656440a768c5cd07f643740eb411982323b42884c23b02f60d9287cc1812755439607f841d1bb5438e30690dda24220ea7bbc3a71eed435e11d91c0a07f473400691caa07b116c9e44dad880a0b446d64fbd8e420d8a7dac171030200a27bbc39f17a53bde0cf89429c0f1a2c7034ef388b613b2777c365187e09a2775c55124d93ba620b841916bd3b9e20283db069a0b6a771c11500513b7e1ed83cd07c2399a76ac3db079a0d82768c11300513b3611b80ab05693b060b680289d7b111c2844eb9865a1c0a756c36106c6013c1214951929e25443164ea9880a06142ec81e305b20d92752c4c10d2d3a8619580289b7f175422d8dbf0ab93a7661a830d18e13a2674487b48f330fe42e687991b713a4e61a83b91d093a360dc89429d1343dc0f64e85862e2f6a73ec5dd03c539e60a083669a2b16bc27f4c4f9a2a20ac6274e6f8602396c1824c258b4a16dc61284ee9cd7013425b4e67a236) (q (ReplayFast.packedGroup 6 0x519627c9242a8c708cc16f54618ca21c9aa2fc23305590d1e1f98346a8bb19449164347868e5012a2dc02100360482a15c3ff2855349e3878d26a8b31a6416f54578df61c8aa2ad11f0ff1514e3808545066951461cb93fea89f1acc9fa876ea89b513464b839f191d51361d2839b1979512e198838c868b0c9c1a2544984a6109489247038a8e1c0aa23cfd702523d62a22cfaf025e3d62a21c75b06660f9aa20c01f002203ca3b3c6990e0a1d9aa1fc68b096950f637884f90dd150eea0291211a7550e6118809f056950de10d821d05590d1e0b18346a86b08c407682dea86701040795431874a10baa17c41519a135a6222844724de35a2a16d1cf0ac150ae1dd843aa853100c3b843af883e0ebc21d54278d16116c25b54258bb61ac4311538b8bb61ac425d938aa8471bdc9df8738a84303f40c5941da83a216aa0fc3bb0f7150761ed8a60a8371b3c9d151f7a3ee29828fec0bf23f91a561978a6085f30be434a541981fa216aa0bc25d05fd505619783e6a827012ca08c6490489503e32482dea81b1f044134ef38a5e3bcaa05cf910b5e45eaa04c1a70bde480aa03c6731cb550161f985c702c6075aa00c7f927ff1054217511f87f617343db8867223d370e20d8dc2a7f31c3486e511f906a447c3b252ef851a424a3e2c05325dd0dd60c885e906ea1f140f553f7a7ee323c1d18cbca7ef0e641ce8c968f73108421d43478f720d1a2e2c5cd07f6171441a53f585c20b749f9c04b25514fc6010801301e54fae80f93eb27db0a1c1428f3ca7d70a0c80f53e9889211142ae53e7809601241af53e599a21cbc69653cd83b639e29ddcd9310e1284619483ad26ad21761dc8a1082e305c442e536f881200549e08363009e0d829abc1db26854d4e00b800d01e94d1600a8c4ea4df008c00a80f0a42b08d490a523588121c742eb877482e34d4c21081710ef210243f25219989e01141af51958d9e484a79bc27f1e6d3a4e720862c9c9319243228364942717bc93742f5823e39220b8d19505ea05c45098e92a32b0edc17a4fb38a7a3e4622d91429f171a743cc42f585ea21727bed357085d3dd615f937a9dab087c10e8300936340ec4d842f5840a0bd2671c4071c2206149a14c4f86be4ef41214bff84ae0c0a46cc75d24690bd609182f50422284c46c8b0c94230ca490c48d982e2284c61a8cf71b721efc43793531056479467142f585ea4d1418b8d3107fa4d4c21088d9087526c618193c704ba00a246cc32926a610841fe93cd0e0a0d8c0d881bd02fe4eec9f242f5a6a64d1446c86cf05e923660638b3285eb4d1418b919507fa4d4c210843b136205c49f488d9180234c45088b330f3236e434c82cb0f7e21bc17a842106021d1c3a18f7505363e2a508c3fd26a6108421d8317180205c459987991b721a643df886f14220bd61ed8ed505ea0d8c11a8237037a05fc159868b0dca11bc276870b189d284606083fd26a61084720830104ae1ce47c8879905963df414d87511f6523661fe842127960c1418193c707b60d8c0ae817b02da05fc46c8a1126de2ffa46cd3e504aa00a446c930513ed4f963858bf4a79b43745995195a68a1c149f449b1824605c41fe9353084210ec8ca921d23b203c49f293cb0046074415f93c71c821b646c9823713620d92720c75b1c814876024804b06c946561fe935302e2048c9f3921d27d6465290ec3db057e03c4024921ca32b03dc1fe842108764f3415a82ab0dbe1a0c34386d9043a0c1497e91d9002a01248ca862ca79b10841fe821b069e194c11a91d901e20c1401181d1279a364a9f5c4210082476407886cf278d4fa659990dd1a614f9e0b88c5b062e30029f1d3e306094f968ec80f1002e0afc9e393e385fe19dc926469581721a52383c7070c1d43e62ee840721f1369e3458da6a7c31edc9d453df8dee448c39053dd8a8a16e20c0c407030248724efc9df13c200a29ecc51f0e554d0e9de934306bd4f363ad83e6a77b0d7c3298362a64f130c2844e9d8976147c28286c7264d372e1948dca9cc7398c74e531f89764c7a9d6c3610c9e3ab29cfc2ad056a01c48a5539d8bb61ac43ba521b82f6486a9cdc0ab0d160aca8fec6990a3e47f29cbc67322954e2e92184e926ef01348ec5369a39a00348ec5365a1fe20ea9b1c5d509d14d4e9a2830d19154d1e33c8738a1bb43746dc534582e2316a994c1b106bd17163df85c48d8716d405d84c10d854c9e28f85050d9618b4351931f8ca213a2986c59d0abd4bd62d885a30abd4bb6117939ca5d71acc6cb5247845e10141dc8177248d4b86887842ea573473400691c0a53701b403882fea50f17cc88551a983464da20b8c17110b9394e1ed834f05b938a67148e5282e310140b891a9076a08bc908c7790d66406680c843aa3a31d642028e1505ba16941ab8774a3530edc8d451b5880a08ec94451a982e24c7c202919f88421de421d5197880a08ec97546b9880a1c6c35c876ea20303240ea488b87f618320b8c88b142605c42108cf89f770a3c149827920a5392636783029117284c4458cf89aab0fec880488b82e210c40b8841f11160f541e9840502464c7c117910d05ba0d7c35a9251002e452c0de86730569222e0b883d3080a222c98f4d458d6a147c3764b03a6ce2b16752862c911708bc95d82aa82e305c442eca1319f12156202919e82e3) (ReplayFast.packedGroup 6 0x163c5168aa11e1e2ab2a9cc005153a525c7ddc2cb05923ea267ece491f752ebe28985110b1e33f254ec283050a3cea526c5130a222a7467e93051625292e5268baf149554de2a38a44aa67099c30e9532aa6b455423491710ca20d92a99c07504ce4dfc30883290e423ab2a98c4090bb64e2c9ce86b1276d54bea6b86eaaa5b2e648ec552b8d06452a907c64b241e1afaa94cb992395549ea92868d1d5a187439055258c8a19241b055238dbe13a4a90c64708dd547e5888ce701922a52438c8712a3b1a2ca85c52509694abe5358a7906162a52875c5c30b7e16f458f4db180a636c2438c52521d621c4a8584b10dd64b54957550ba1d61494342950b09764c74a8b4b8d8b12163c5c6551b9e0a04cc79d4e53880a394aa8cc075264121c629284b521d621c48ec852529421b7c3428dd72a1711c425749ef9c62476a438d0eb0a4a17d443884b10a4a08143be950b0dd521c634286810dbe43ac2928205080e52842fa877d0e7e1dd438a817703c6472c25d93c509fe4c742d385f3142227bc0e28c4f006e088443849ef880e072c1a581b902b65464215903b0b12163c4f755199cce290aa8bc5890b1e3492875c525096a43ac11d84050bea1494a5086df0d020b7c16e804907b60af41af951308721df2875c525096a17d400980150a4a528436f86810d0a43ac910862d2a260cb43be83fd2a2a0144029843906bd545629284aea1d7004c00a94a129c207342f984ff21d618b419695130efa0ff421186c2aa27004c00a95118812541e9e08774a9431674a50550394ae2b6c60190dd1751531600895069f77090ca814f3d842207c40f7911b29893cc67dd8f3104f60a447964f319f763cc413b8f3caa1f176c274550d8b3e3ae2a85c6ab0d6211c2a84c5df0d661ac48e581e2aa0f014c96581aeaa0b17742745503989e479c1b2550183961df439f85df0b7153fea6593faa9fb09ac2ba42b18436087415854fb8dbe1a0c34392212975536e10d94daa9f3032455d54f78bce1e4c0f454f5846a0152a79d4f3110a0c2c43f54f386320c4c49a54f181564f5266bc59319ad34262c98d08a9df2dcc5a68a9b157d03860708028a53f0cac94f46278c32189c35f44db8c9e136a080c32b02010276308809ca9db0b7c16e91c507b64f9aa71d15529c553ae9f380f2a9d30e7c6bf54e78b82170c2df8b24a9cb30fca71c55f06ba1572a70c00f001a0482a6fc2df14852a7654e851119fd38e62028e38965317042e185bd165146ee8dd90889387164c2c789c2a9bb16242c78d02962b164c2c78b149d83012476054db843a0aaaa6cc86f10893a8610d864f1d421afa838c40520e105360a684fe9d431014169823b1d41535e32684689c5b193471654d5872a10baa69c17b00a945062f39140a9a30c6418d9496a913101491f822f1b2e4ae29e9cc0729124f4c2c7830f149d533ea5a8c06a99b084408f8a42a9970fbc1f683f115cd53260e081bb2581451e8a381ea947728eca63c0cb018e2b0251dca3b01a2287a1a9c04523350d261a9834883df07bc0e254c582f65312526c5130a1a2932a62c16d1dc5530e32887209b63101402680511b6129b65188a6ca9830f6c1e683669c9b101411e864505ba211c1ed8e4ca97f1b7c343846f09d952f62c4858f19d152ee3168ed5290152e60b6817b207552de87384e5095d52ce19594b2a96b2aa418d948aa96705b40ad54b1834215daa57c4af038a05ec23854ad80e601d440854ab8b82492aa54c5d9080e38440c291df0abe1c7c98b54a7861a31baa52c5c10b7e3392a4dd11b1d433a841f351838772460aa44c3130636163c5da4a998b1e164c54c4aa98b12163c5544b85970a179c2fb4b9d8b1e2a84532882b155929b65a6949b16b1290e5218a6d29122e725ccd3e7243a479c32586450dd5290e5cc8a42a947187430887209693086c1108b48a4ef1ad428f9276a943168427f532b80e601b40e2473d845e1cf25a4c62b0c324caa519c84507e24442518ca3316920c4c5184a3386160c64519549f8bce1064331549d8b1e28f25c2cb85169e20ac5c0549b861a28da66ac90f03d92d3e5a7859116a52e76a4d8b9c980f164c2c78cd4975f14445f04a6d94da2ebc18b8c06a9370c241868a48a933163c5325497973e16445d154958b8216fc2de8d169703164c5c054938a223382a48c58916ed2e162c78b84a91f16bc2844fbd86c61bdc522d3bd1f79290e5218a59062a29125ccc31906260c6c5cc548d8d3a35faa45c5890b262f92521c30b061e290aa44c3110612297aa43c019001a06228b1c4bb01ce14848b154858c52185c393545988322e528abc3fb0f6e219c41a9157017e5162a38c70f068d0dee1f3837b05fd3f6e32987229a4f3f6c6938cb49fb71c34a384d718bb235c2061c03301851f2e04487cb23093f2e7e587531fb55206a2d94810c5900dea418036a7ef4fdc5e98bc7072e2f6a944c2312511520e00f801902411bf688586fd0b71520623a8023024151fe27c84aca8fb0cd41f3547b876210eaa3cc3b9046a027c15554778dfe0cd21bac41b06e951d62eb913a8d2b066434a4e7d881639f2a39c1b924052a0e2ec840b01d22a0a2acc55924a151c63858caca8df0fc43b2546d8a8616e2a35c5d9231d0bd612982f49ba71ad46e94783881a1e0aa34c40d07cd519e12983b310b1)))) (q (q (ReplayFast.packedGroup 6 0x47c6f0821107fa10cc91052ff8b82170c59a522182fe520c3758699000e07149958121017202ec91092d907ce16ac27f52d987be0ca497f522182fe1bac25a94e1243e4d026f0d4e10dd6101c0c29509153b08143be41518bea045436f92350efa054425d85d50c464d8c233820523b105462fa81150dbe48d43be843307fa21f408f8a9d023a48846f092d901ee033c9a2817f023a4f54a5c91670536094c7208151035e53ec2f78e30a9730c0415583db22aa0d8c38b94fb089252842af534582fe392479e868d0ce619c4a50830121a20f6c1af94e32266071296cced5030a3844724811b23961c5c00a93e70c5a0f6c96c4de18d021a146f08e6f1d5a1c5c0bf9345297539be1ed83291cdd2a7608a887d023e53840bf8e49153a1a2c236817f26812a7608f811510fa17d481f8e1102fe392436f923529c21df41fe9259189e0d941ed832d0e0a3a94a4086812a0628f454e8004a6835284995855f0b4e477294fc3fb186d49d6288851316253cf6008832b02e6313a708c4071c2121f62fa811510fa1b8c825487d83fa047c2f98e31039a04542fa877d0e7e102443e8f3ca09748d40fe877c9e1f03cc11d904b27cd047e08a85f5023e372a726c541253d372e21c821110fa1df2543c1cd1b95246e1fb8a86823f04542fa8439023e1df4489c6b32469047e21c811f0772290a43ec4071c22061491a871d2a12013413448719132143444a44f5a6820a3c1498e6882af246c489831310f9045608a887102ae13d428f86b525aa10142198f0f1c9a49d415c912505ba19cca44c22f0d1949d628f92d509765384a5095229e1f147c91d46d1889218a430f87390ae913d60ab8115080a21c421c86d1040a13d437186e503de522499080751a2b3cc45ccc59317d113d60ab8205087204542028779169210cc5cc811d022e0ae427a82db019e08ec72095170bde38c4a5c91db14892e6636895170bde2e640398d14973317bc8ee4a3d949a28f2368c1fd02ad13d65cc80f282af045420288710bea1df435981570976147c2ed939d2a1e13bc38d804d08dd0d2e1d6842b069507be20281170572243416e804b01e5055e08a85f503de08440bb84050efa177c0f180e910e21acc3ba8e530e36072c39f80fd2a6207146d6835f265649d410d93210da21bac27b84f5221654040ab903a8da31b94346861f0da204047878c06aa6317d40f78211022a1df42ef8871077254b692493d2a213101411d91091ca60d7aa94c7390afd07be2fa8115023e1df435988712a5207bc1bb923f27a554a608f8871292952fe1f781d8a92b0ee49e953cd843e0b72915c2b31485440632786be969f4c8c2764a3d954e143454f411ba43a472a08ac8710bea045408d8a3d0efa0ff451e851f07720814a968b4f18830ee411a92152436534c32891e6969f147ca5f86eb26aa49fa08dcb4f0ef217d408a8c41042207c408d811f039a10243ac83b922021b9415992290c3e18948a58e21235948a610881cd1e7904062a28100a2032d3c3ac84090ef217d408a8c41042207342f983b91c623cf2620c409077205dc0fb85df03c6472c81f9229002a004c90d876924552d3e08a83b910e217d43be81fd169e142c37186e50566459c75283b90bea1df41598075056a08d48e580cf046e0ff40fe9167086608145ce8e41170a312c88093b9106a164c6205101a20252ec12b8ad1061a2b82880c5931199312e62580c92772164c61d4c4ba79a032c5704b4f822a0ee42fa877d07fa54a443880fd040a2e745a786df241e2ebc8674b4f8bea1df410281fd292a0ee4a9a8baf299a2e149dc8b4f0bce53dc2fb818b10620714433815d2202312a5c2d495170953369e694cd15c3164c57054cd81963c2c7d48f970d3a126458d53cd8b262c4a568c59315d9293628985111a0104562fa8871022a28f43be83b707fa147c25d81fd040a2ca4a9694cd0d321b7ca988ad1149a525c96d87990b262f9a526cb49279a29347985531a63a2aa2568c13315a204d478682911e092b462898be715a21e645cf54cd8a3e12eca5084ee947b147ca98411590e20454372850b01fa17d4a998779299a07dc60394d10b1e2a84a4f8a3c954316fc2de8aa0aa6717d43be949507fa0edc0fe820516923e2c5ce93cd2a4f525c96d93a9170b1edc3df883110de2e129e6c0fd062e2d3ca7b818b038a2574a5c4b9d973a52642c7886d14522a843c78a9a9897312c7ec8c449f1729347988bb3a92e4b6c3b6830d17763e2c5d952db8b262b42526c0752a651db62c78a4e822b045452687790bea5334204817703ee177c0f193431422472c81f83d307b648741808e6f0ed219cc375434b88121d640e585df07ce0d2c3ba4115949a1de4204875910e217d496d86eb0d321db4350876929ae001c9e680f7042217cc08f8115023607c47188e210692534ca4d53cd837e06e420481f72a12078ca7093cd07a60f6c1808e5f275b15eca8b52db8ef217d436f8c07299a06e420480fd03ee177c3ba871b252a15ec787caa9171a2ebca4f85bf0b7a0c6c5f54e5b8596001267ec1a71021293643885f50efa0edc1fe843303fa2934375809d241e4eb41ed8329065a396c737873929c24de49f58a57175e4232526c5f50efa21c41db820503fa10cc1fe95290dbe549c1ed832925b6538492c8cfd02ba54e45258a4d2932) (q (ReplayFast.packedGroup 6 0x8140bb873f0efa07142ef8ea103c61c6c38a9353022a28440d785ef0a1216bc8b78575009640d415a830327a5284620381cb065228440c082b301ea0e1405a922c9d53542c716c6d901721b9423c4b378bce1ed43db90f710622b160f6812d0bed14161108504957315842af871f009a11b2554c407097617749db84e90c464c8c96347db89ce38b2282c3db065a2b121a5c439069603ec05c85f50efa48d438e86e30daa08440c291df1d52169c282434b88721f6c36786d501f617d43be84090422177c0bb81e3256e0d2a3edc0fb017211e428f8525087217d43be83b9081217d410881b90bbe05dc0f19353180e2aa43ed857b29690b0e2df85bd17d5065e161869681f7065c07d86d50d8e1b2c36e86d90be602e42fa8b371b46449c0fe8ab883df10144f7884706c608f40f74b37880a1b544f786c70d961b742f981cd08722cda81fc6d909693e2e7988be59f162f8c2c08be49f1716342c38bf29e7b2fa42c68bf89b6336c42354b038c5a0af45814e35880a53b20cbc1fd017217cc9098ebd01f610142fa877d0d6638d428484c303ee065c78782de832f086c11d81969c6b03ec2fa877d0d6602e42f984050a121684750835705ba0f5471a40fb8bea03ec79e86d520953cf60fe80b901f617d43be8f3d24693aa62d785a10ac103ee05c8ea901f53cf637184789d531b8c36a84789d4310243ba4e8d861a30e26f0c3131b970c646094aa98606290a54ec3d307920d820f7c32d1b5103ee0fe80fb03de2a7437286dd017217d43be82b5046a536c2f98ebd0a12065e20485a109861dd40cb835d038903ee0fe8a9d0a4a02e4521842901f6301ca688aa897030c645d44a9d83de02e42fa8a9d29b62a1c36586c703fa17cc0e68b378efa1cfc893835b88120d6a54ec1fd15392ae62fa877d08121cfc0e6910b0eea1c6c38a876b23563cc44984a9d950e1b3c5214a87817211e227bc4090d8e1b2c25d85db273a543c98f951308dd07be21c83b903dd0d6e3b5877483df3a345214115803e004407a40b981721b5436786cb0d8e0454202835b09ee07bc5438847047a52041969302950f17d46e544f783fa17d405c86d506b648d43be435b81721b5436c86dd0d9e1b2c363811506b61de421c8205080a13f427d843303fa4c8403994ad150e12d427b884727be4eb227bc405047a4c8ca4084e909da169427b4a87880a4c8403985f529c227bc43e85e1238a0f841f1823d2a2e1bf42bd44f785a239021adc5f501721b5427d86cb0d8e13f408a840513de0d6c39f84f70db2368c9428f310d9e055c91449ef84364f3243ec40505ba435c17044f781721b3c36e86d9096a52521adc35b0ef905462ef8774822b054408a80b90d8e1b2c36786dd0db21b5491a82f909f617d43be83fd086607f40f784b513de30949b18465150d07be38f87172901054608a80b905f213f436386cb0d9e1b7436c86d503de0ff43bc8433169221f41029369153a30949218e410b3e168ca4084f702a236ec969911d1e6215d4a454a9da6d20be425a8b9d1f1603046dd8a879c82520243ec1fd03dd13de258844508ba18b20f7c0b909fa1b1c36584fb0d9e1b542fa877d081207bca2d821106b754042ef84492a0d07be2fa877d08121cfc08a80b905f21b3c36c8a8725a648aa08fc87f0612221208ac0b905f21b3c36a85f508720454108834b0ef904560f881cd087202e417c86cf0db217d43be873f08122a1c1a492d3055e290a05cc11501720d6c28f86e3023e07bc48985f51539047e05c835b023e1b8c08a887d09ed0d6e08a80b9122610142fa877d06b60ae46cc842106022ae425d86b525aa4d8c16e867308b6522255cc11510fa047c2fa80b912261df41ad811d08422ae40bf82b9080a07bc36f86a51b462cdc16d835f23820ca4195804d29420714899855e966f1a6400382b90602045c08e811b266a187c7504ab99daa0ae41808405039606147088a8315721b7c16c8da3254a0d7c30f8e6e95731bac16e811b25e50d6e05c85f5022a244c3be811f15721b7c35786b510fa10cc59b92b902fe368ca708405038a4cac25a92dd024211b416d826925ea0d6a59bc5f5022a02e4489877d0866047c55c86df10fa516c7088ea9239a1c5c00e807300ea52b49b3867b26261cea55cc0b9022a21f408f84f7880a4c840bf932a823716ac2da84fe817321f408f81150236142c28f852509ee1b8c37292350bea1df41fe80b9023a1084102817f01ee033ca7389ef0e2e1c7c38280fd038a062ca7b8b3717022ae415982b522ce0d3c8aa92f507cd2ae679e81af0a7a15d481a8f311bc22ae259bc17f065247dc1af8c4f187e005497a8e6704be3cc455c8a2f168a437459b4ea58b8216fc5f740b98bea48d43be83fd086627bca70871f08da1c5c382817f246a40fc70894e701fa071499592f503160484067815129ee02e401b8b811d4a0f9c29e9481069e15d433c82b527d64b6c6f0cb3721ba28ba4f7c17f06ca45541344151865252b409081d101720f9a08dc87d023e04542fa81511bc2046c10883fd0ef210cc0bf8117023a1bac34c8007038a27bc25d85d524420cac96c522186be13fc2d385ab29ca0f9c8b382b293df1a64003809d24420ca41958e6f035e0ad42f7823513dd488646c93bd0d7d046e3758e11153a1c74358811a9bc317d408a815110fa) (ReplayFast.packedGroup 6 0x1b3c36386cb0db202e4295814b040607ec0dc81ef096a13da0f7c5f5076e1df495b83ad0856345491a840901f2008401181d12a2239042cf859d223a15e4a8b40fb86a21b6407d82671b464a1479884050daa27bc05c8107021617d4105877d12664df40f74267817214ac1a886d901f612d427e81070216099c15882b3056a4b4c11a8c4b041600a431484490daa17d43be9035246a15d44e54267817203ec09c83510db203ec9428f3105f202e429584b509fa041c085810f0d8e1b2c36786d50bea033c105877d0e7e48d413383291896270c204876b26de4ff475642678bea1df491a84090e7e12d42158be51c82446c88e924506b503ee1a880b90a5617d40a5820b0406099c36c82b5046a1b3c6d192b71b760acc15886c70d961b543be873f01f609646258c2501f2457c25d950e984b102401181d12a2218b49e083832a1903ee36a92350d961b3c8a580fb09ee30920f7c40913de1b1c36581ee84cf02e429583510d9e1b6436a86cb0d8e17d4105877d04ce3cc491a8dac9c43179c5a34dad896a3cf2133c21d04ce007489395109a2b102400a8013009a544c02593c10b4a195c74941efa78207ba5d9c3f7253d272e5d989cb0b022712625c16d03320712620c23b29a5309600b800d01f12ece2c3858d13e51da697081d886a317d45d9877d017214ac61283510ed2069c9894c258a561ac42ed8623027211e21a8c0b90a560d440dc93130ed33104a8b46c38a5611e2282c58f18190d4605c8c41184a14ac3b483510d06536ca1f84790216041c8a594790a0a17bc7188029020305b408045058b2653721a8c7690dbe310405c8bb30a560d4499b813905be439c25785f50efa312ca8b43518ed21b7c5d980b903f617d43be8c250856102429583510bde38c4625931d0d021a1407d85b70a0a1b0a625cc4b29423a82625c5ef0c8a1a34338814c86a31da436f8c410172080c8758bb303f617d43be8c25081214ac62586810d0a11e408583511d423ab42ce8e310a090d462048d1506560d448fc4d15a96e4ca4a574c4b88f203f46038be5171a312ca4f4769976602e40fd85f50efa3104612842b08121cfc29586eb0d321a843b486b3000e3454159921b08f2042c0838e212296187ca4d4d15817214ac68a926b1e6212d45cc4d15817214ac25a847926fe3e2a620c0b90bea2ecc3be84090a5605fc38e85d704d24fa42b0853d0a824b0c085810722be0d9c8ed84611881312e1878315181614346044c418b2616246854c258a56044423c4bb3841602e25d7c8d30e1623725cec5e70bca2e4a594c5ab0a012b863288470950f179c5204a11a24220aa1c2ca75106a0f6c87a434b88324632132ca9b154d055e07f913e822b04a4093812d1e1503ee2929331096902e608a80b902ae147c29286dd0dc6099407d8e3526762aa4a71834b03620754a8b434b9c6a4cec55494e3047610144f781c52a2e17bc080834a863f20c42fb40fb840a055c372811504ca1b8c36e852501f602e42fa8211063e4cec55494a90bea0844202817703c603640e291091b4627bc3be873f1d42394c6d683e7070a0c0c8828077249a187c0148101299d0e1621581a7070a3e2a132c157022a149407d85f5087208441dc877d1226177ca9641d58bde15da0abcae1022a03ec05c8157087210cc54386d50d9e1b2c3638b29040a449c13284bb0e5613a42f781d502fe4c64991884683ab12ec36a84e909de01349e286c70d9607140f781d5263e11ba132d201224e368c71a94e304ca111c00e850104ce17bc50842659c6a08f420289ef1b4618b41968b9d04ce099403b838f0e66545a5cecda31e6210144f78e35149608f4846862d0dee433a594cae10969055e5708115080a03ec05c85f504222ca46d184790daa1b3c36586c713de449c2fa877d2a2200741338f3102ad2ca608a85f507721df448985df249212d49e94ae181724cc223ac13502663c021a5c1a51d7a47ca08ac34b01f602e408a84750a3e149436e86e30dca48d40bf81c50bea1df41fe8ae10bde14f499d85750ac2538c38b82b5206a3452570d33b155215842af871f08da0034a624aa98b4e523a23ac1150bea02e407d834b08f21b5491a86c70d9605fc0e2877d086607542f7853d034e449ca16857483ab449c90085610abe1c7c38b9209088a11d48d5862d21a200940d74115822a1b2c36786dd0daa38b41a580fb017217d4554821107fa1de42198b4915c207545948b858bde1caa594c6d50dba309436586cf069602e4594926f256e39045c28da91b76099c7c54b85802e00340784b29a24e490a0eacb292a6a03dca8b8bb3038a05745ce8baf299a2e1462581d4976706940d3914b1e620acc5d94ae18dba12d2554c6c70d961b7436a8407040a05dc3be85df1d42544c0f1871b0e2a12d455480f50042008c6d4411586963aa4543851f0dc6142c71680fb017217d408a821121d60ff43bc84331692545c2f78ebd188205740bd816d173a2e1462581d515c20c5c186913315a20acc12a91ea98832d2407b90eb038a04040d281a720962e745c294a3228e310415980291eea452a8a3d133249a3cc2899d133292d412e07b80cf21d60d941b183db07be4deca4d823520963cc4a938b9ca2674ea496d50d7a28e17da825c1c506c601dc1ed832927c6098a508cf3105662f9208ac5f5080e))) (q (ReplayFast.packedGroup 6 0x1374016802f1afa374426f813f0e9e395226ec08b014619ac6a18053054a1d6c2d187590b621374091812f025235f46d584df23960ddc8738e511fb6158226ec08b01460c843358d4322b60a943ad8759109a393c26e874f013a39547288fda811719ac051808b0642093c3a78d6281170c840458633091e01748154633864218cc051467b8e9e3a42319c75b0eb220843a78eae89cf3abc3a18eb2831f1d0c763408b8642128c051875b0eb22084136805d0642022c0c78843072647ec045883d254e39fa0c7d0eb04da063a127c75b0eb22082045c05d06421984051826d206e19ec2738ec3026a022c1ab83551de237ac319802f0cfe1f84756408b80ba40dc330824f06d6251c77a8eab011634ce3ca91891d5215a439d494780ba40dc3ad87590e863712273c67b0642456c136805d01461d6c3ac86751a66489c7608dfb1e46251c3a184e7236e181c7ed8d9aa36f1d6c3ac8fdb1dc9139e32a875d0eb20d5c1178ee51b36139c35f4f238642028c02e8f231a6537ee96f8ec69a67456c33a875b0eb23acc3a188211d5d19ee136805d206e0c84699867b107a37ec8db84f91b6d46de190805d1e4619ea6fdd2a71d5519ee136805d206e456c32a832101460a94335875d0eb61d644a3867b0cea3b8426e86bf0e9e39446e2cfdb1de119ee4a38d330cf6371436b80928cf719ec8ad4dc58e86456c3ad87590cf613e46e2882186ae3f6a3ecce4b00ba3b4c81b87dd102a46cc7514321a42e028c152866b1aae392c02e826d0eb637ec75d813524560c847698ea324c646dc1b58033005a00bc88e8e871b22378c76d80b306e64a7470143218eb2199c178903706421f6421688210a3217d43be8edca457028c152826d1c96485c6fd8b298b6a2ca26fdcea325ae496c6fd8ed2a42f028c152866b23f3355c2468ea2814719ac05182b29bf713e46de48538eb61cdc39c856906d61162051c68301450dbe9048eb68147086c3248853245a37ec335875d0eb6456c316836f1cfe00cc0518d67892a3a7c635c6e51d6d028e136875b18d6390c759808d0fba0e4c051436f86de120c34589d498d71cdc0d3873888b34984754436f84da1d6c71f866d06de3a5439b87390ad20dac8fc922f242e11621b7ce3f07b20f7c396836f071a267a429d22b245a19ac6ab8c6b22b6214c6a54c6b9a860f8c1ec83df0ce219bc1c68d67060231ac6af48538896353c6a192491ace47e4336806b04da1d6c39b88530e7149266a78d4304da0dbc9318d4f08fa354c922c6e51ad548b69168e5d22b648ac3418e68a45b19ac159866b1a8e39842418e3b04da48b496b8e70a45b1b6473d522b8cd619f415951fb893647ea914c48f093639fa910d189240937ee33582b30d0637ea90dc3e307b20c047218eab18d70dbc1788c6aa4133a6c2418d6a9bf7086c1ef83d9071619ac159864923ee1d743ad915b0c5a0acc1ef83d907161a2c4ea92091bf6359c75984831d2937ee4cf836f06e637ea904cd431c86120c71f51f9a3f2352c2468e7ea3f311fc24c8d4ea3ef1d6c983466b85320a8c0db866b07be0f641c591f38b5616c42bb873aa3d7122c73051e9a3be3982335c66b054644228efc7511d5d46be73d874b1dfd46368c68487092639fa8c6ce9f09023a0a8b7c48b092e39fa335c1b7054e0a6472582a31cd2380c1368ea30cda06f43358de2a2b71d743ad821b088a195431651478ea23b9289fc65f0cc2390a899c6d51d3544263aa8e778e9239da87acea31d0e120c6ab50eb8c6a18cc748429d80e20a7405650a580e2011414c80aca11b194468a507d88fa132431c91b10002462a838c5d52502159217cc5e705f141561cf93fea09712ec8ad5019806618e422b47cb85960a143e54fdf86ae4fca1bcc033052a0de27c5c27125193c9e2ce90fc85e73c9c1798f4e9eeb0db44bd4f3f80a23cf602381c49e674be413e82711e553c2e78590c3092242923f8c33d067e3fe2179c4992149093617982770cce09343f892bc9e4f11fc2468f489e1712147504f0186d61e449174ec1805a09e47ef4ead80ba09e40434ea98cda46ba3cdc4cf00721e6c8f44ea1a15e11fc8614e938596186a729d07d212d38d62e7855c9c5b16bc2d0855c9c0f17ac87e4dbb8b4e180a6d8cdb11e4e3cfc1388f329b6336c4144827d204136c6817827320a936b61ff90189aef100c3b74d158b9e43ea625c329075a4c0a620c32d2775309620187790ee52f960db84ae9767170c51646a78d4e4bf24e5c6b70e321dd24e1c3eb2861213e2ec938e8f170ecc703445380be114a054c03101511dae13d8d768ed30fbc5d9469587661a52381c1171ee913de199870286b70f840038699079e0b821a8ced5109d0d0e23e878a85f317041a142b187de1da2133c1cf288507be1b0931906bd043e1fc876281f702e429585f506a21b5436c86cf0d961b1c07d83b7075a1df439f8409246a07bc4f78267021e042c08384fd085612d48e884f707c21dac1ad8db10b3e0ac436889ca85630f6c1588ec105a241c2158cc41037206fc96042678bea0edc3be840913de48d439f83ad029607ec0df842b23a20f8416890710ed64f042f78e3d139507be1a886d50bea03ec1db877d0d8e1b2c36c80b90a5607bc27e9235096a0eb4a8b89c30da254442cf81b903a907be1a886d50bea03ec1db877d246a) (q (ReplayFast.packedGroup 6 0x1d6430383550c9e3b94256863288a7002404584dd17e10d060458ddf068213740048bf08683002426484cb1bce05046b9408b89360d0433d85b10b4615741a08711011600bc00484530f3e1f845f184b303821d3c32f8ded0ffe20048c487af037638223f0c54b0a9a358c0e08dec8f3f0d741a0c711011600bc00485ab0b4616c4743849b0aba3b5c2a58be309661f841a081b30aee380c2b68bf2868339a476b83d107be378c1b1834117891c4604588071d0e1e7c259802f0b461d642d8849b0aba3b5c9c687530a961d1464f8e691db60d5438848078f3e1d6c2d585b10e9e1d2424d8d631df60a0481a8e548f3f126c04585a30b6215743cf8e871dae1f843a98e688fc706f46f147e18a9618f401785ab0eb216c40e08de30f12201c3d681bb0aee380c2b68fc10e1a348a3cfc02f0cbe43ac3a78e910fc21ebc70481bb0e9e1e7a3f0c02f101e44e43c48ded03821e7e1488e728d832144360479da3121d743ad89210c5a19e48d98e3e8937194c24d466b8cd63a1a3a0c75b06ff19e41bf87388e233a1c6f1866ba52620048c4866b0cf246cc725466b8eb61cdc39c856906fe3aa4725463397ce2f8c3888bc286e339a439685ab07b20f7c2d88e030afe0e3c2b8837117a1181e02791fe86df3b743a18efc81170dbc29386330e8a022c319872d0c92126c3a691b9101e44e40178e911ce6181c99e854d1bd9181e80c86e10c0d18ce045802f0c661d6c2d585b11d2a19c481a87411c7d18ce2d885a30c92126c2ae808b005e00243ae83e30eb616ac1ec821b0c6619c481a862d0db60c043358e550e8309e4429466b8a96227c493831112d518ce3728efe8c0f3b943a28092811b09f4046449b80121d6c3ac932f25ea1c821b7c08b06de002432486db005e1d741f1875b07b2086c372849b124218b4339830105de396224dc6e5093619cc2b3c2791cb1126e32480090d190dbe36d86e51df10bbe1788bb081171b8492280090b6a16ac25584e50db6022c1a9850881170f8c1e8808a805f11ec01782ef06de455424d85670dca48222b3c5670912120c74145679aa611f46a5449b805e11ec1b7915505de353c6b38e7e86df0bbc017847b09364c8c1b784dd801216d42d184eb028213a224dc49b05de0024027817f2821126e17780090b4616c424d941309ba4c542b082ef08f60024324868d0cde19c4339802f07b20f7c1ab838d0ace3acc90d8e608acf12342428d5289bb0bbc004849b028200bc2da85a309d20dbe372836e893700242da85a3093630fc27586e109e1126e1f183d110590bbe177802f23f10bbe01782518946122c6a741f5a452353c2408d4a8113464c6a9848f1d3d00be0048045005e50443e2808922de3a8a045c14505c100be017806d0b5600743ae85b50eb6086c044808b1d461924128862c811700bc0378dff00e2390c0368db7011e00242da85ab07b20f7c04581f5072a09fc1b6838b148e2cec07f8bad0d9e1422044c48b0111022e23d85a30b6245bc8f5932322e63062044c02f00da16ac0378071001216d4044808b04a319bc284408b87b20f8c17f8dbd1c960bbc0e18e031c960f641ef87e31cd10226017801d0eba1d6c10d915b0c5a192423f8e86805f0024022847b015a052423d8009008a02b41f183d1005e021e043849108fe3a7a043ce7f090a3a0a017cc3f216a4552016d31705c10026004802f005a0a6c3358d4f09463a8a004c00904a200b414d802f1d46022c74f82971cc2021c13683791d5602247fe43798dba3ada0b2c1b11bb90026017802d05363a8c14b8e610cd60de40048da30eb61d643a88fdb1d5d00260178087005a04bc6c4804b025236dc091825105363a8c31a803304da091c8ec91cb066e074c0ed84c71bba462c403880b0f5a1e740b2800923f50de6017802d05363a8c14b8e610ca6477a02dc05b23f50d763aa874f1ce50946128802f1cfd0946017802d052e0a6c8ad86791cc20944751408b805e00b414b829b1cc23a8c0458e7f22b619e4128c74b1d65022e016808b0ca600bc1ae8ea705363a8c043813504da1d743ac8251098e132c35f82d91b11094631a803304a2462a1aec02d053600bc04586530a1619ac3ae85b50eb6168c34c835d09d212c473f84c9138246ac375435d810e00b4017813505363a8c14b8e6104da456c32c8566814700cc95a408b811600bc016829723d1022e017802d05363a8a044c84307262b92043c02f0cd6353a017c02d052e0a6c335802f1aae1d546a3402f891a00b414d802f052e39a4043915b0cf21d3476d4087805a0a6c017805f1d0e00cc043826d0111021e02f87952312021c9128eda810f017c0458569240d00be3aa802d005e456c33c82971ced00be247865f00be00b414b826d014600bc72e8e7306ba08d41179265006620fc421913907261e7c04384c7024604bc0948d81239636ba017c02f091e017c1bc435d8eb61d647ed402f81463a44247865f00be09b48d88817102a1e744218089264a21a40178d851d1637641ae860686431d6c33c83890e81028e016829701461d4472e40a384da114a045c75b109100b6335826d0642022c6a1802d1c7e126c89f9265107e44e4045866b1a8600b471f80a3049e34e472a402d8116390c029866b0116350c0518321054a09b402f802d096a391c09a9290805b022c190866b1a86) (ReplayFast.packedGroup 6 0x1ee001807b00a619548ae407b8012000c3e283d107be4c0a032c7551cd9016e1fd9111126d013e285811b00061954222875b043636a201cc7951e0234ca001c03900f6016c28584dd000600bc0048e7f009e3a8c25880651d4e05046c484cb05262f82032c0031cfe013c751863500b6142c01c807b096210f426e802f001216d42d587590992028c67f89bd17c2200414a82811cc2390c12784531d5e3aac347865b0e0d013e01c80031cfe00cc02d802f009e3a9c31c84c923162014425808d058e07cc0328eaa811b000c73f805b009e3a9c2648039006600bc31c918b10021e44324843d00121d743ad821b1eba496400a862d0ce219cc0b28eb31c863abc04683571cc100e602d850b000600e408d80658db23ada027c0030dbe3ada01cc0031a9e016c0018e7f1d4600e475384c9008a142c26e802f00120f7c2d8821b009e36240698e4304f61dac4928db700da0192069c05b0a16046c004805b0a160d52027c6350f361f9c0818eab250a36da01cc0031cfe016c28584dd005e00240a0804f1b120b1c01c84cb24be201489c87a1107e034c6db8103250a3aac7fe8291024a3982081ce43227e09ec6bd4065826e02cc8e0802902d606dc0ad405b80b6019400181031d45059632c866f0ce219cc7558eb31c861a3c37a82150c1d040e0018c6a80b7016c032800306f23aaa02dc0650206000c0178e7f031e3ff441f884322720e4c1218d4f20321524017805b1bfe1c44757929302c9090e0018e7f005e002412187ff265e3772121ce7f1d5e4a4c0de8ddc831f000c148827b052639847218d4f024b493c8b984e68207000c75386e31d6d022e13c812f00ba4bda032c0031d3d013e3ae87592201000e001808b00ca3aec02781031d8a0a4c148827b1aa63994723924f031d040e14982911aa645cc73240658116046c001808b0db23b2a001c243009e022c01780090682019436986d9020613240018dc9250a159c72c8d6b04ee070c73d410396524a14727827904ee356c0e18e6c80cb090c00480650992132c0818ecf02823642081c34104860194265849a80cb0d04045800906de01940a08d91087e04946b7406586de0d04121804f011600bc00486311d9e36440018dbd250a392c13c8d57026e12b41a940038c72019409685170686207c40e80030a0644e48c487a320fa040c30583090d3d18c61a0836f0937022c2da85ab0a020496027808b00124a1424d804b0c620a4c0928d428c6309ec027412580da04dc092449b84f635f221fc5b50b5635721b7c36f0486022c26e802f026649f405f83e307a20b8476782cd18990dbe1a086d50116193c1a0804f00120d5472c82791cb2013c13d8d57009e00bc004827b04ee39a48b986071dae0dbc6f1866b1db50d562da85ab08a5090e12183418116046a121c24300124a1471f804f04f209dc6a581c31cb9090e0458b28809f022c26e802f0012090c1aa8dd9265e0d04743865f21d6013c6c2867f107a462421f83771b6510fe0329204809f02fc1a0800904860d546ec804f011600bc21f82c7059a4de4745443f87c60f4474d84ad02362e7c36a82e086ab022c12183551d1644cc08d435582ba022c12184dd005e00243ae875b0eb2086c34c83411d0e197c318867f107a0d544908be717c21a745cf86eb09361e748d58e95087e38fa24dc02f0012168c3ac85b10ca608f42b286331d21114e9428500887f46243c8843f042a48bc75487310c1e300c34d8bf086ab022c25683418486022c74d86d90235090e04584dd005e00243ae875b0436114c121864906aa090c324834102ba022c01780090436126c97a875b0eb21c8224dc15d0eba1d6c2d185b10aca3b143d78551124e18f2121c453068200f40ae808b09ba00bc00485a30b62090c32985650936197c33d8eeb1d8919ee95a91291bf9126e75d8ed7099215445f5424388a618e41a0803d011600bc3ad87590486197c33f926d107e15242a89139256a19ea121c4530c720d0401e808b09ba00bc004875b04363aec2648be1124a462c2588805008a212c12182c703e636a476944538682022c017875b0eb2126c75f864f08a63aec32f926d0a92154433dc7211d89126e24d834102ba4bd4045802f001219ec33e84ad0a9a2f8a33dc34102ba4bd404584dd005e00243cf87090aa22f8c49384ad0cf600243ae875b04360504327863d1b211e7e00484cb17d61544772811b0da63b5a388c75b0eb2194c390470980123b940a08d9a86ab1324384434180120d0499785b10b4615741aa470997c2249431ec6810c590d560048341265e022c26e802f0eb20d5476287110c7a363438484b10f3d1c26004932f1d8a1d642298ebf099e2fbc3858bea8c7b0024997808b1d8a18f426e802f0eba0f8c3ad83d90eb2086c0a08ebf0e1219243d787bd125e18b4339866f1c8e0c0476182f117751ef63ae875b0d0218b438589268f5f1d643cfcbe30e162f9a384c43f0eb23aec258865f17c624745f38be10cfe1c2434d87bc8e230d541a081c1011600249978ec50ea63992229c6df1d950d560048341265e022c22984c906aa19ec369811a8cf7192401780090eba1d6c10d8ee50cf618b4339866f1c9e4b5c770467b8a96249a1aac4cb0992002499783550cf636046cd87511b2119ee004932f028239b48a38ece86ab0024997808b005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc2458f4682573d0c24b8f4c80c7111c2248062810f179c20d90d6810317b47184009831e0024013c027088a021c040812b0c0211fc75a4087804e1114043860108fe3ada040c447088a112428b8f0b00c717f42fc85b8804f111c222844903e6142c78585ff0bf6021c09585b880131114013808102ca063c00484910292127484e82a120ba0aa48398f0b0db21b7c850909f0d1e018c7e6813d0b26126a004c149088a3c2c84d849721720aa415382a120fe0014830803f0c8208b485e82f10cce1b7c85d868f00121b043e4422d888a426c24b90b90db23c2a0b2c18f02921114785826d090a11fc24590a7054e0a84002905f00d6059436c90aa82cb074c22281650dbe42a20b2d0370fae454c2818015088a008c31d82cb0d1e08a434f822d1f2e131c09180f282930524222836e80c7018c1264081804e11140c78081002a007423d8f0b015a04f40b28491092e11fc99b90b882cb1114785847b0c3e185c0b2909b09161a348534165888a121424e933721390206013818f02ca02021b7c24f1e8612147a2424f892211fc7a5408188f6187c30b8445049e3d147a584810101093e23d861f0c2e093c23e84930d1a3d32127c47b0c3e185c2228f43090e1a347a34165804e063c0a4c49902c9020634693a4804f0d040a4836f1256093c2958015004e008c00e89df031e074c22288a901e603240408f091e2a3c1c24086e51e19093e1a0836f1256093c4fb81d30c2e005401185350aa222a419b824506f2138c0788311063625c44d982b907fe0b721bcc5d50c4a187c30b84470c5211141bc84f10e0a437435a895086f3111c22284490baa1594278815d0d320de46aa436f849e0d044fb84a506de2782252c4a506821734312861f0c2e18a427989371056209c34c89510aa2261c0a3923e89e7093c1a089f707f6189430f86170c5221b4437878f0f02222c54d88a912a207ec10588ff13664fec82a83a51332261c2028c4a894b0d0412789f707f61d7c312861f0c2e009c00e80150c52008c382872310760cdc0bf83b910da21bc2a8878f0f02082c29089b313be415454d899912a2114e194840526bd0526127834113ee0fec013801d002a11140118149115206f41b7826913be1c14871443f94222a6a1a1c3ad19f90d062c9818e849f063c2c6943b0a5615420c7c9d5031e0d0c11389f7287606ac2a8422793aa089c222853908a5089e4ea824f06860d0421f81d3002a008c07984a5044e275c44f80c90a6e17fc7d744a58682089c00a81d30046275412780f3068610fc4eb889f019214dc6c58faf1b1a17ec88543438686063c50b436f888a11248a183550a5906ae22284f2831f0d0421f89d50b9a06ac1b784a50bee089c2f185e70bca181c28d818e8c0f112447b94b113e512960d5836f13aa111441887b710ce20d449b80bf0d3238020d5c341035620c43db8867106a133c49b41ab887e17342fb85e30bce17940d58a0c86df10fc2e6860706821114418836f094a275a2b3c0c910d514b62ea93e8868310fc2228567215e07cc29689d50b9a111c1a0883b10da1fd42fb85e3095a1b6427f43418e1627fc2b3843f03e614b42e6860f1c6252842f18341063d183e21f84450ace42bc4ea86d90959182e22294028c0f17dc2f184490bee16242f389dd296223c22b3c52513a907ce2b386010bfa07ca2b3c445215e3a0c74085168a5b2754222849b09e7149c229449b8b9a1d7c30b8629088a22a42a881712876209c39189f710da09a43c7815d1aa9093e296824e887f27542858445095e126c05386290ebe185c1a187210a16093c22284f30ace2264385843f216e3a4474785168acf0d0c27983fb1fee21b43c78133106913ce00a81d30046142c12780f3088a227c4eb80c9087e3e7c6c185fb09e5126e2858445093612bc0e9875f0c2e009c00e80150c52008c2b389f7031e277c21f80a71152154407980c902e21c343918f9a8acf50ec0538550849f17441274551915205c44c344f3888a3e7c6c284f28a2f17ec279c5ff221506ae9e886d10356242224dc49b0a161114257858f09e6063c2c489dd0a22029c45244f38b1227ca273c58f13fd13761fd87b710ce49ec41a44a58f6e219c6fa8d548937142c22386290892478498e81d5034e447222bc44508a7029c257443f899613243044379a24224da1b7c7b710ce35542a8883a8687111422485cf0686157c1aac70502ba3b421a1c445089238d21a0c44508921edc4338d55107605743828564849f111c22293c509d61a64121c0bf0c11089e2a5854d1da107ce2228e971d3617e4885418f888e111422485d50aba4d8c27587050d3202fc2e24165888a127c246909a824b273c4e288cd28762602081c0411cd5023631d87ca80f7017c0188d60809f14f498690fc80731c74625402f8abe4d442b0402d807e115a004c2cb05064612001c04f005a000c8ad80090f8a00e473283571d8a1d3c3a2802e80731d343aa802f9d8e19c475d402d8012000c32a8c3f07c60f44016800300f600243e28357265e456c01784a7094a00e400184a5094e00243e2807b06ae456c017808d0e9a1d5436e8edb1aae13d433c87d881a715b4705402d844e00b201ccdd51cd2351c73091090cf238ec27982810071028e73d808d8eaa3b7203dc009000601ec32a86070b4616c42b0805322b9) (ReplayFast.packedGroup 6 0x285c045887510f200242f388ad10ea220c6b487111131022e0fe82050102142c0318a1712ba242447185e72765009e14a828b1e55007680f8283050e09bc8294015840a007430f80150116107c8a5820b07764e6c013863281170074105926f019e00541dd80810a16018c50b81fd01ca10ec201866b0bce0de404588c3061a22fa072c0230c4a0b14040850b0276018c50b843707ce0c943bc866b0392179c04588c3117e237415b83f90b8210743ab83c7063d022e2e1800927621a6a00ac081002a1b941dd82050f72100c28140158776081430b801501161ee420183fd048e039415a408b8776185c00a87790116091c15a86170c521c8c102812481171de4031820b040a022c072c0ab004e1292045c0b9142d02061058001088a0204102926f24fd02060318a17044e020410580e48103089c30f861708ae1a34222849b010242a485d8457044e022c1548f5309062752045c44509360204854808b000a00fc32090bb08ae089c07c82a11ea6120c02f8d870a7208247d440f98936020484484452152022c002864104da000486a90bb20ce01ac07c90370fae454c23984811f5103e6155808b8002126c04090d52176199422290a908ae089c14d84e520ce3d4c17884830066258c0458539060604e47d4408188ae089c36f8205004e005401180f901023eba29cc9c11282005401180f523a6225224dc95d13da1a6400086ed0ef21a7450e4481a3da11e2104c139002a008c104814a88af000431286170dde1bac3bc86be844f0ea42018445095e0004312861f0c2e111c31484ff08f217cc22b94810ef210840e1843a8413082407c413b8002046c292851f004e1d644e789410936120431286170d7e04ec4e0869d044d120629280270006250437286e11c6e0b2c7764227888a3a2c75380011d9e1204113413b802a008c09d80f4893716ac0008ebc8847000c72d427b87c61d820fcd01b04f23c82000c00100c6285a072c8710a22144c4e04001884626ec00087790751000628b800113da039428881ab1165039628b800113da039430f8617003a00542228ecb1d9207e429c89330cce126c86c86d321a60a1c13d800525e241a2333c1f901ca108c4dd8001002a008c10280f90a0604e43599127270507e621189bb0002039400a802303f23ebc10280f283f322cc0728423137600044f6801d0046049c0648fd711c607e43e644238a2e039421186d91c79145e01389d4884700044f684230a22143445989d50d9e14e44bc830f1265108e36780e5088a25e4189830f116624cc29c8ea113a9039607289bb0d9e14ac4bc83131165039607280010dba1b5c28b850b0282187c314842312121ce4333442387fa108c3f246678282267c22480870752062c0c89383154628321d4c2050a0505061fe83a881cb000436e86d70a2e142c0a0842d131e199c50e8009104e450407241419376000436e86d70a2e263c1f583a50cce2874281814127f607dc484466793da185c00a802326e21a3c07c88e3048e25740688fb70c170b2c7bf45178cf64dc433341418ff2219c9258d3b0e0a1bd44ff40e59376238c0fc8908800303942638447088a145c36885dd0a3e541427586d5215e430c86987310cbe18d41a08005028209b493292e7107a000491045178a06145c36e860a868318d401f828725cd039622384450a16145c07295050a0503961a086d30a16111447180e51166144c25689d48683142c28b834114391d1e3a5875121c21d1c84947518e861d4484c474ba12e43a43a590de8ed74a9c3e48e928ec3000c16e4731888a42bc861848121a507d60fa90f48e234ec454d470987ee0b340ec45038a062872383c00307c60f4416e46f58bb24fa2368c447088a1b6c36995048d83206c419469f81fa142ca4f469b915a4ee44aa468f881a18c435994752909182e30587831ad119ae33588b6824b111405581bd004e09a4092467d8ec20e2a33dc5c10b7e279a335c0091205199e2e185bf119d18f68d3843a8c6722544a0830d12c518c620686b30edd183e20690ca8c1714d428bc5db0a2d039622384450bba14d407284ea8c0f05e473e45fd8c2e18a439187270bf7175c2fcc7790d664e0a2f8c7791051159687f93fa8aa3103c0f143a987524b3a29cc53b0c1514b6193839b0e5e0dd2279d02504f23ca2267c5f12961126e85784cf1f5d08b620f838a810323344e080d11281018e03182070102083c2228537095e06f411689a9036e126c2c289ae8103018c2228537095e13cc34586170c5202042e985cf0bfe1c840de852d001224bc4fd83a70386394a296c6290c2e1c842228baf11a642dc2a68ff88103018c29b80808a2f111c2229392810313cc2f680810db2180a122c2a70489140e00488e289e7111403184e38a4612b2113c0031c4e3b3c7708d491b29018e01384e309e6018c3ac89cf044e081c46644f38c02007400a8023039613cc46688950a3a270407980c91b3d13ce0a380ce89c7111c2f6850101020074011820d03fe1f32252c9cf0012233224dc449025717ac2bb4027804e164c095858b140504ae224812b03a90de643a800911590dbe2109190849b1084892422d888a112495541f38ba605262f58602825706dc0a484450256063c37282f2831f12342518499213904ae0a4818f0dca04aa0c7c44505e504ae222812b02cb)) (q (ReplayFast.packedGroup 6 0x190401f80931c9609bc8c287d1101207046f184910f1100ce051802d1d0e3aec24880a3005a00f401180330006388c1428d5704de392c0e08de300e2087474383e307b2168c2d8855f0a9a30f416483091b2231dc36a815f060900ce051802d1d0e000c7118641007e00f43ae875b0b461d642d880330d7e131c69e880b0f1a08ac19b87231dae15742a583370eb61d643948d050e1a3b5a019c0a30006388c320803f0b461d642d8864b279e3b5c906880b0f1a4e34115402d807a008c001875d0eb200cc0028e83007e190414386d51d86196c0c9918d1ffa0d0441f84c72272454c35f802d0456192c2a4938d1d89064e0018005050e3a0c01f82c70aae454c41f918d1ff900ce0e1803282bf000402083df0b6202cca644033804600f40af84930066064c36a8d5e8327000c69f8287007e18d43ae87590cb63ff41a0883f098e44e48a9802d0c3608ac16386bf0c961c3c6b14033804600f40af8493000616d42d585a30b6200cc09a829303261b54715885724e1064e01181350f660a4c24986d50f4e3aaa0afc0031c2e070c6a581350f6639fa049c00100820f7c2d8821d038201c414e81bb02b64d7201ec0a300060f8c1e882dd007a385c74582cb18864634743403d8b4616d427480a30006024c01e86570326057c1148005231a034a114c00102be000c3ae875b0992124c06989bf0dd638bc31686750e8638ca0afc00307c60f4416e815e832700042d185b509d2000c1f183d105ba1d743ad86590c5a064c7118ebb059613244a24193843a19848c68e47099226fa01ec0a30126168c2da84e900060f8c1e882dd032600f432e8661231a08a42648c3b059638cc3a08e0e84533b1c3a08e468327000c1f183d105ba028c0afce231d760b2c2648491187500f62d185b509d2000c1f183d105ba463431c800301a600142648c3b059a35e401e8293062e34fc0a18a96807b000c3ac867f25ce20fc01e91391b9a11441ac85490e49034e31c803f05964fba049c0030eb23afc7138ecf007e1904143849301a6024c932883f2272454c016822b0a920cdc39240938cba198404987411c9d034e0008ecf00061d743ad86571dca034c32c86610c5a087472740d38006389c320803f24ca20fc89c9153005a1c3c11540a9859a35e2051c0230db2008c372811a8047000c71b8eb701a63b74054829b1be6057c74d864108fe1e244009189004639640358ea9244a15a414f8efe8047028c75b80d31dba02a414d8df3000638dc0af8e9b0c8211fc3c48801231208a46b5854d0b62168c2af92230326493c70580231a0508a60018e3704e646e472c87411dfd057e0008eb701a63b74054826d0146191c94a8eff0cd20a6c6f980031c6e1d743ad85ab0b6215d42b5815f051a271c409862d23c619cc72c827300d635ac0dd8e0b06e641120afc0a91d6e000c71b822904de3962054c0a901a63b7475b80a30b5616c4178848d090a35ac76582a915c6057c5cc85330aea0c7e2c58d2c85e3000c71b83e307a23a6c904847d05523b2c37082dd1dda0b2c5d4429f8eb619c439b40a981a63b7405180a91cb20a7c5f440a980023adc0698edd0eba1d6c1788ef90cde02a40018e370c8e190c74d876b1dd90bbe18082ee85e34b5c75b41938b5616c40c9428d9d5211dc72c80692446382a0c9d2230e8215fa069c0d30e923bfa069c0a3000638dc0698275051a39649278d6a81a73adc24580a30e8239640c9873b06d60e04069845883273adc245865f0ad23aa40018e37102a210c44040a993a218b2051c0a91cf6028c8fb82f081533adc00080a9043a064c73d80031c6e1d741f1875b07a20f7c18f8edd0ce618b432286470c86549477e92091dda0b7419f82cb182d0c7e054875b0b560f641ef85b1063e40d41c7431f81520e248d740a986d639ec0018e37032635ac1448e591d6e48bc3ee839301510b165df839f1781064e0c98e590eb616ac2d882c5206a15d2162ceb704520b1473d832105e31d3477f42c59d6e39ec0018e3707a216ac1ef85b11c1615dc2b681bd1be60d7c19e8ca08453000410e875d0eb6122c23f8edd1d3619cc323862c8327000c71b8e7b050606dc7058eb70ac63e2c3eb9153000638dc242848b08fe3b2c76e8e9b262a064c6d082291dd90ade308873685430f641ef872d071a461a14dc0031c6e0a6c1418e7a8537000c71b8285038235aa113c41907de170c59b81d8841314f42ae41ab80020b8416e80b3229d04ee000842505720ca4882913103a20d6c9f38029295a505a092c3db079a0d7a070c00101ae038207cc0010c9e08e2031c00100b2033a00ac17726bd00261d692688003018c50b844508920004281884f09cd0006004890900c6285c07c89ff0b7a00042c08a0c8003018c50b80150002111c2f7931d0d3e142207cc0f91166005400489090832018c50b84450892175c427855f11c605742e18b3721e103e60d585168013049400480f9143904960fb88e281f303e40e687590bae4a1a07cc1ff01f2285c506858113fd03e622484ce81cb0fbc82a4015802a26ea011c5711dfd00561d48015004608143598c250ef218c42fe83ff04160edc78780e481c7038c16d40e5a5c610ea045d26704e60a34837408188720ad200ac063142e082c00a82050102170c5d988bb062e22fa040c20b040a07f4040850b00c6) (q (ReplayFast.packedGroup 6 0x5f648580c71171059e04f82310555045638e88028173094c868405d822a11d478d812f1ec10166173842d058e02e41ad805d084244c415c83fd07ba4f9c0c9843b02ce0d8c1af822f0db2016494d821b0276473c0be81b5031e2f5c3978bfc831f16b42d9857482fb06d40038d651db23ac473a848f0cbe21a4420831c8173017421082b907fa446c881818f049e07840c7842100ba0ae41fe8e4102ce44c421d82d906ca192c0be81390daa064c8cb80b882fb0c140be82fe849f43cc11e804b053507860c780bf08420ae41fe8e4100ba446c898843b0ef21dec6cc815b02e2471c0c9813901d203b490e887d156628ac38286990b89063e02e91050842440c15c83fd221a0b6c11d818f04a2045c9f1418f87fa0ae416d842100ba24343278e412236056c8e380750499059e15c805d07fa10840b38ee706b60f9a0b3c05d084244c415c83fd087601240c986d908420ae40b390f307fa01741a683e700b2063c073929b045e093c0f084b3059e06d45f4424f8572059c87983fd084201741a683e700b216940c785b709d24a6c11e8049096a05fc237418f88420ae40b390f307fa01741a683e703a2076c7878377028e4afa0b3c05d0d32001c882842103b60ae40b386110d760ddc17f827b249a082c1e34165831e093c0b28f4284f7059c32181bd1b4505ce0b9827b05220a3c792427b82e640b41498f2082e70a0c9f641678842017434c800722060ff488d8049053501761fe83df0eb21d6c001836100ba09ec325872107fa0f7c001835f08420f8c02e82db27ce10ec0b983f880bb082c1fe83df00060d7c1b0875d07c616d43ad85a3084210ec21181db00ba03dc18282ff011a059c32886dd09d104661828ed50231108e1fe83df00060d7c0ae836100461d6c3ac8205037a05fc39095250c963b3427a803d174e2e8c9828aca87f3000c1f1827b05b61b540c943c7802e003407943a98bde015a1c9c90f03d50e2619483ad06c50e062e580c905610de691b81e685830b0435343738a42490a0b5c5df02d6078a1b8c64522790d762f381568307103c2ef818327550d6625d840f0bbe1af488a80ef1bae25a489743518d7a373a07cc2b9228a0bfc88c80f905b50d0615c80d9022e4dea190c18b05e343dc87742ef8a461f4a16bc7b710ce3554883876285a70b4c16b83e6812f028404b8028855b121c28a919924090006059804900010a8661f84db09d902c615c80b1224900d66aa803510690a7e2e682b100b602fc34c880c853b0f7c3ac83d100060d7c3944155809a1f6c23886510ee90006000815485370004620428d800238e2143c0011605098e000951084a300048ed42458002526a11cc0011f6908ae00089b08453000474e41f5800236a20f7c0012075077e0008ee28233000408c41c18002399a0ddc0011dbd064e000835080b3000402c417d800208e20b3c0010c09057e000936682b700046c9411b800205f2069c0012785030e00086a2815300049e040a380024d72049c0012379023600091aa811300048bc407b800218b2014c001005101961fe863c80bf0114122405d80924c42016c04708d500ae964838f04c5008e011802d00561d6c2d585b1206a4422011c02d00be0944016802b0006017c3ac802307a20f7c884835d00ba4c641af91d480bb1d540018e131a8e38ec72e866100ba077c0698e710daa019202fc02b005a06dc1ec83df071647cc884403f8eb6168c3ac85b10e461c94328855e80671c948ea855e805b028c01640319a222c74652943b1a0d00b6015802300060f441ef8e69006200fca1b82ad00e2017c03d835f0002000c7118de300760a0c1f183d107be16c40db80a5013e380c0ad814f005200b46c882db0592353460b8a5b0f9e04cc3d68ebb02d218042c68c1c805b02bc6f180031c46084c0598dbd00c24ba4743803300fa00b476784df05963aec0968a5a80f706f4018405f8062000c711807b1cd100fe01880031c4639a4141803f1d0e022402f807b1785017e02f8030807f000c7118e6905060f441ef808d03de00fa046c0031c460cfc19e8ed72632378a044c47f1d4501ee19e87e280bf000c1e883df257500c60018e231cd20a0c1e883df056a00c41b08ed7067e2f0c0fa803f8006388c0198b9b05960b2401f40318006388c6ab82b51cd20a0c75191f900be247c044807b1d0e030c6f180311db606c41b840318002000c71180310eba1d6c33c862d0c96023476740898006388c734828307c60f6472582a11db6214c33a82ef1da501ee001875b07a21d641ef93190ca20d7c391403f9b2201f4767402b8056008c21c86010e7d00ae0e1802a805b168c2d89278805700b401980a30046000c01f809300f600147118e271a7e386c09a829300be2134015929080f701ec0448c4280f73aec7678d571d4604d431d8285091201ea049c6d5023500fe001803f00fa1b5404980051c4634fc70d8d791c560a4c0b34093859236446c68d351b1204d43d9403f800600fc04981350152389c76787b31d4d02a60498135007a013400182cb1c46386c149805f2521024e0018d3f0596356a01fc4231d7d00f6001803d0152389a01ec2cb05923652019c00307c60f4416d807d04f500b60518003005a388c75d8e870c8200cc163803d1aae125409a828500f63a8a01ec3e307a2000c16d82c71c46) (ReplayFast.packedGroup 6 0x9ee1f883a50aca209a098c27b040604c2157d365085d04c609883b3063a0be4157827b02620e641dc8473072a070c10683dd090e23f21eec40114020f744cb440187de11f21eec52d0b1226121ccc8b5118e23541dc852d11890c7609883b30372188431587390af50abe0fd827b82620ee4200845104f604c415788870c32004c3158021076606fc0fb88890e461c9c01f8877081e177c29681e31142024407a42af880200f4446827b02620e5430c821d002618ac10d802101e221cc1d981c311121c8c157868b11260e6420a8777063a10dc44b427b880209ec1ee81fb03fe229a1eec1310772112413d840102620e541ee81fb037e07dc43f8873110e222420a8327123651c444b889b0a0e162429e88a084f711242008131072a087410d83b3077206fc0e182af08e609ec22c844516b6103c2ef86df0ee911162398445007a084424088c511d626144bd85e70726064423a858f130512062398481118e265c21787f90f6e50142c48475132912061938481116a23f4a3888f30bae158429e84878b1223e2240c3270a5a120446b88d50b1e23442eb90fa890351c423a89f508fb179c2e1842f05621fdc3fd80bf21ee1fd40f685f701fa142c0a544758bae158429e8a011296246c4ec8e190b26271a22cc207041a221c444887710e60c9c29694711142345444d427b88b2081c106827a88b3111422c842f04061fe444388a71156219c9c44473883210544764459888a10bc3fc886708b224e445e911312a5116621787f90f6e116450788db1312162448d9405140a279492989f888b310bc3fc886708b223149c488d688b310bc3fc87b70b9a1c2402d427b8026086c010887f111203c443988ab088e105413d805a88af057468a4449880204c401e888d03f623bc1ca83b3077206e40df8203132625f446483270a5a51c44d689a50a7a3c9c2b0410d843a087c214810c888b0fac1f68938880300f420089b6886b07fc4794401863225621eec3b302630884a1b94db084606dc05582f902622984a7941318802224c09883998b26229a098c889073e105443f81b70436081c1ee839910e604c40c888a1086e225c2998434886f246c43f44358bd6188431585d10f561b7c27787390b51100618c893f127610541cf8593129e081c1cc88bd070225146a086df10190be601e89b68527087410f8de8831f177c2a841319ff60b247b5403d807a10844ac8975061224c4098830d115d04c60528130823f14bc712403d8802047c17c895904160a4c30c862b0eb21c8c009802100460814078803d0d32189c3cc852f118a063c76281331b35100608f82f912b2082c1498023040a186431587590e4616d4009802101e2236c01e80c70c4e366c297917b02f90a4e30c862b0eb21c8c10d8447110e38bc0118efd044a10e4149887a85f3047c1e887590442086c1db822d86be05fc5a4411f843e088408f840305f1047e08f822d043e006c11084350889047e1168449023e0ff44a986190c561c8c12783fd1272100445e821b086e3b4484b904d02ba1fc208fc22d023e112610f801b044211161f381cb0732033a08fc437080208b408f839904360b34305427b859a09ea1ccc0130042050c078427b85963dea116c11f07320ff421a94db045a1114107827a888b0ff421a94db045a10040098021088908b630c862b0e46087410d890b049e08b2222c2cd088a082c0784445843a086c16581f904ee3dca13dc401043a087c45c892d1252082c2e6887b27521ed487b81fd11ca179c0ab827a8733087c11082f987ce082c228417d82fa262438789f882fb1c343858982823f001c88d817d023d08b622284f2821b043417f418f8e1a236a08fc3fd031e10d421b82f9023e082c10d887f036e08941168889073240ca08fc18f086a086c10e801d043e36c436983010416047a17cc20b110d063e17c818f08020ff430c862b086e1c8c22484570436029443f84470b8a0b248264457814a22aa224c0a510e50be610e821b05f2063e105887a82fb001c88d817d031d0be621a82aa831f04c40c782f88263087410d813085f3087410f890b061a09ee6f4891082fb10041fe821d043609ec21a82f9003a05f445c8915125a1c342e242f98246004c00d80ad004203c425581bd036e083c0fe822d031e05f445c892d122e24a44728457106a106c2f3812d1d1109ee13d8435286d09ee22c840107fa0fa410d827b02660014164820f03fa0be213dc0130042048c07882a9043a088410d80ab0cfa083c0db81bd08ae09ec46b8a0f0892171213dc5131196273413d85c488af087410d80051f023e247b684571ecd116620080130042048c07883fd07d20874110821b0a16116421a81b7037a19f410781fd08e63de47c18f8d1ede115c7b44473843a086c17c82c9018e40848178fff06da231a17cc953129e0be447344598dc20eeca1b4457867a3dd2228c013003600840e580f1019d11264c2870d141d111e455870d110d1116142826f1e6907761ff8013043e086c01081dd13dd108e05294da87f30e5c8ab940087bb07fc43b437783fe2412116c21d044208b21a6c41912090c762e987ab0a661ac49ac42e78a521f4a167c1ff11d50a4e345943684f725fc38689cc849f24e4386895283c32454386892c83270f241c5418f862e087410f831b062224f449a84211bd1)))) (q (q (ReplayFast.packedGroup 6 0x2a2051c01301450226009808880f7004c03d4029802600a219cc0130d2219d427e86fc8507014c07c403d823e16bc7c84013807a004a098c27705063c7a009c13100260c544db407f8a9e00ec03f413192620ce4098403d807a0ce6163801284e73ccc82d903304e63d02045c08b24ce409c1409048863b095408e830285ff053c030877e85db0cbc9c2407f829e01fa16ac53f20950546207815081f30d5c95440e385aa0b441c1408d8e0e1d74212914505720bfc3ad808d0c860f4407c80e3028613d2071c3d1084a1d6c07c80bf0e0e0ae434c800301c64f2c175885b1806182456d42eb884a0ae417f825d0eb2103417580a3039e5052175c40d0eb2109415c835b22ca03e2110c4250441047e2ea811e853b1d6c14e42d380060b4a042c00301090ba600192f28293173c0a4429387fe1ee201cc40900710a362ed89ca83770f540dd405f8c92017a143c6a91c0908b6212837a8457101c9ab42219daa08aa10fc1f5050d08761e98e6e84371034908420980060d22100c3b9242906ee1f181ba83bb14f40ea417d8bde4652086c5bf17e216f45fc810d0c0e016c6128b8117bd04362e18ada80b7170402d8a550b7a2fdc75285c315b208140bc8bdd1cfa0c645d3405b8b82170c1018ad8804b0ae46e9401b81ce48ca009c95903ba04344ac821f0436004c4f782df21e60fa4206840b017e262c01289b500362322012c98b017e237c0be805b0626105c187820101ce0d541ca8025038e02fc10e821b0eae20d43da87bf10de20ec19d833f08aa0ba417581391f7d080646f88ab0b9a0e94158405b91be25cc00dc5cd106a1efc4378826802704344ac89b700360f24209821f04360b6c05f86990d661ad4009805b12e6259c1f885c90eca21bc3c0842f072a0e94116895e80b70c4c455889707e217243b2886f0f0210bc1ca83a5045a221a009c21f0436038c00988df04de18241ca8973061e0096211892c80431d64a34401b8d32087c10d86b30d6a082407188df02fa006c4b9896f0c1202fc16d8405131607ec17c88e880371acc10d821f01c6237c20b830f003624b4211839503f6080200dc41711be0fbc0e38699043a086c3ab893700b6219443683950f1e0c746aa898b06720cf422a82e905da409c36a90228027086c10f80e302fa004c00d8025004227944b389df082e0c3c6bf8923072a108a104c20912ce0c4c44b4209800e188430c821d043e18ac110821b04120f9c146840b1316237c1498313082e0c3c455805b10f60ddc1ca867d11110a4e4b9888501921822104c02304120a4c4b9888507e2172418d8765122221bc345878129aa50da149c313061e22ac43d83f10b921a2c3b2943710de0a161ca8df6821b04344db895903bb082c10281dc821b256410d8285052604341c682e3069a08041ca8423126108061f7821b043e038c21787f922ae08044968901014a11f21c6c21b043e038c46f43558026006c0128021056209bc2e189de85270d54149437787de0fe2149c21d04360a4c35a80b18d9e02c2149c21b043e4fc416d83c905250d56142821b08160d541f883eb05c624b44c483b904590d5610f821b08160b6c07789ef0d320b8c1bb8293084a0d541ca822d08890d569fd87f913d22864433835486ef07dc48243558b9251ba142c31b115e087c10d80e3050a0fbc46f4285821a241410d821f01c6086c14288df27f60b8c3fc91571431038e20580e2850b087410d839d04ee0a0c1d1899b1c1e3834882898a84df172c15841f983f209bc1428f2c85c7103497542cf81fe527a166c0fb02e1093e1f9860c8413105c4ba420182fa283a0f0c70508ad05f610088df0c4218ac0f0817d075a082439c85eb28e5082610081e111be05f41d68209072a0fbc30c862b0e420b344fc85cd085e1fe43db886703ae05741c689490632093a166c6190c561c8410081e111be05f41d68209072a0fbc2e3842f0ff21edc0eb815d071a0b344a9831905c50b3646f820103c205f41ca83ad041228ca127c20d086d08260ff847282fb0e5430c862b0e460e640be83ef041227e41578419086908261f7820913125014a3887b707864b92104c3ef055e50ec20c82ce83c3186431583550e46080446f837714320b340f08ed102ba3454104943b131508261d2898283c3237c10083551432186431587230bd6004c10d802102fa173c29e82091a2a05746aa87bf10de24dc34c81e1049e0b7c4f783cf07a215f410680f283c30c5418c81e10846111a166c5cd07de086c21782af00b60ac43fc82cd22ae093a222c3a5073e25ea1bbc41906ed0d561aa822c863b101418e438d8442086c70f40b9875602e21aac3c9080a083414994f2863b088410d836106aa0d7a171c20d1155080646f8201088908b6110821b0459080631586210e6e2864100821d0442086c1ca83a5071a0c744c542018b9a087c10d820112b211243db8867106a24dc41380bf0d320b8c4c5444987de1fe49fd837684030fbc18c88af08921fe49fd8201120911262e6821b0f6e219c6aa883b104e0574382898b075a0d92222c8df07de088410d8a191412266c222841501ca0abc3fb87f90e0a1c3487b87b71316370c6aa890502ba0d9c20289591b7208044574445873e266a21bc8ab1fb2226a171c40505c50f761f88df90ec50e660df8d14863b0f2411642f98b82) (q (ReplayFast.packedGroup 6 0x4f5a29fc5c103fa2e742fb88310f6e2cc46dc8c5889270ae41ff8d1d0d6a0d5c16e80ed0d9e497469b824c891f1704249848f0bed124e2e08ac32282124a29cd1e519c1145e42a86070a2d146e2e085f7226a20aa28bcc951a7633a228ac5c1172632cca06835c870b1edc1c2450382ae48dc9dc4295852a3cda27ec5e70f260d7227ac75b22c913ce11790f285ff10645c9415582aa0bfa01ac1550069002e0aa800a89e305543bf44e982aa1e12273c70b1a49137e1898c7e89ab20349aa9150823310a40e686b5080a0ae46cc890d1c821c1c076815b22620462255c227024e04cca4f449b8632529a249c82715f5123e88f88308903209c62f43e982be0fa223ac5df0bf111ce117915688b31acc2f981cd222a176c25d851f2a1e460432881f52475110e31886b30d721c540fa821f0d021b9a1acc7f710ca10bc3a994aa81df177c35e911509760d640778e7d0ab613c2220c40306f10f162e687b510ca1c2449b43798ef20edc3dc4059876e01620a0c779028105d605f82b082ab05d41bc89b902aa0f14249415582ea05542c48a0b087b14f426743c5928607ec4bb831311610f0e3da882f10ca20d493d85f682eb05d4483437982ea0de20e3c51b0485060e052814a82eb05d40aa85e70306170c0e384430882286c3ab83fb08ea166c3f983c302ba1efc436883103b220ec3b285f7017e49ec38290ed0d32142c4f5925513f905d60ba84731052175c24781550bce060c4c6859313a60f140ae903d13d611649c1913b137210341d2848112b50f160c18829131a0fcc2eb81550b86071c21e84430882075c3da87b7104a1fe41e28e991be250c42ad9429137111ce2558419091e05d424d85d702aa179c08a898d074a0e4c2f7847289571de44dc449b8bae060c1f9811513191256328846882eb05d40aa449389360552247c1550b12282a22cc18302aa170c21e84410d321acc4ad80d1153611643dd44758306071c221844108e9121e1f781910bd20e4a240c5cb01a210641584451864e0e6ca3844498baa11220f3c4bb0a364c720c1c1e703062852207c09f0d2a02540144183830623820d9c53d03aa06940d385ef0aea06cc08d84af096a074426191f70aa9000629e83a909763e44000917a8307060c0bac58f13f905ae207818f02d605d401442fd8362063a075c0db01d600a20c1c2fd08a212040bc818f017e07dc10185930b12272445188fb0bce121c4ed8f911cfa169c4a6830d030625b2243c43d088216fc28884d10d8217da240c589140d114624081f70bb205e481e890703ba062c0d389eb133a080c2df8451010d12062c989d288e7062c87e42fd8b821d5c22184410406081424382fd0392179c412882f08e617dc4478513092a1202239c5e70b8211ca1eec39f07b9121e0fb82050406123c24385e70eae17040e483c30f8611042218825105e124c252c5e70b821064562449b8b12163c4f8449593420e76297839c8927163c4d3448f8b1e23d2243c58f1139120644785111345047e04884bb0a3e1d6c011811f0186116c9d744518a2222c20c2c5df0a7a1c740c2856085fb07dc483415583ce285209fc40f0bbe05540c78051027e11c432681508497092c17e41e783ce114223acd550b9a4ab21bcc1fd120d078643387b71aaa078441d41e783ce274c1bc89eb0bda079c2e8802308ea11242c889fc88eb162c50544498976463c29e81d1039e11240d290fc8893046c01484670abd0de622481e713a611d4287837888eb0834458439988c24f220f3c1e703fe241a121c45b07321c146df8e2d0d32090c8bd41df83aa4c4c50985430a8a1b64a3f81f508c6077a22cc81b09a90de621e84411b1e172c2b341e783ce0bbe2e9877705dd0ce61f893fa83cf286c0f38207041a114420c87570392110c22088b111c2173441287870f6a1f0ca5f812703d9079e10684510bc6165c2f488b11416148c0f380fd01fe11e4367897683cf106410688b1040e23841bc85ff0a460fc423a85af0b6216cc29e931d13fa116487b81e7031615ec2408339240112063df94d88673363ca5f89eb017e5194448833888b30fc43da886508b21d8a23ac4190aee062c0d381e7133a43dc3fb905486f3148c1778d410b3e449c4f5857701fa222c0c5837888e70fc43ab81c90886110441287f710ca4fec3a9924a88b327f4470854f1aa9115e05381c488a3083c4dc4449840e2382223c3fd235911161198687056908261688208886f1c5c03d443582e22a42211c17115650fe691a871d1cf109f68498f5b04fa41ba1f4c2b907960cbc16e9119009600a2146cd291a622ccca1d8cb6830712ec207828d0306072c2eb87590b720b540ad854103de484a1f1d137049d0f4611792a0878711042218786874714748bb439d88b617540bc884f2506150406d8097095d0e662ea8ed11076057443687a525050e3654e8810870717dc2f3837b8b1e2e3a1abc6b50fd50d562b7856b20090d362f6851d24710d26802856b20190bae10391c08027004c17540018026000204bc013012d04ee009813a8357004c0d540e18026038214dc0130535087e009821e84c7004c131433f80261bf211cc013047108a6009822883eb004c0fa41ef802607ba0efc01303bd057e009815e82b7004c0ad433b802637ba08dc0130235034e00980d28187004c06140a98026) (ReplayFast.packedGroup 6 0x33bc1898c8489bf137c06e80288b4f0ee46d245a38832270a13ccf3b04f241422b3c6e51e6115962f3866285fb06940cd853f05f910c629284308ab7163c63644818d1602ac25a415199da32643858c9281d303a40a88a830a7a05e42b2818e86ff0cd430e924c83b70eb439c40e9a4ee03a40ed815081d303a420581510bb22a0c6b8817922ea19440f180d909360dfc8ea945723e24e1429f437f9506102c2ec817903c6036424d91750202120438b809723e201e41bf81c482a305441044481881605dc080855a81d3054493b80e91532076e6b88a8326a245d2074c40b01d2076c6b885d902f22a0c8ba81e323aa0364141c49b0af5076e0a881f703b65272104c58f155d076e54a8ab705f22a02074c0fd0bea1df493b81510816120406c80e903b6040424d8097005215ec0fb81c500ea0ee41d682091ae245d414190430ce212d4045850b1492016ca4f8a2e84132a1c074840b03962a849ef859b0e721854196847106ce12bc104850b082617dc2b3882e8b371844338847109651206708817703c6167c2ce85770aea069c0db81b927be3ef41b2832d21ce12022b8c6bb0d5201ea26fc4df0051159e87b81ed14810a5614a827c89cf150c88e44df812649ca0c2c2b903090efe021818e860f03a411882de830b102c944415182a2215418385c10b7e139c0c28d20860f07dc0a885f510aa137c0808177060e14f46b885d9150645d40c28e1115721c5c3be80d9012e00a424d93d523e207141d682830e724d1c3388079096a022c07e850b293e2f7a183c1510ae207dc42a84df0bce339c28885f7105e43dc1ae8c731062219c677830719f63fdc1df81ed0ace07aa183c17703961d640c7910501b203a4660849b083607b407e83068ae315c40a8859b06260c6c5de459b82ee0ee4117801525da0ca492394a323ce39249cf457182a207dc42a8571070614442cbc58f1a3115c60a881f709be10642f3882f21ee43bc0f68567831603f4367855595520752183c5ef0aa21c5438d815b060e16bc2bb44df96fa137c5be81010aaa0c6c5a34555857244341a891b50aa900260d3800886a30ee411780952731054620581510b76159c2de85c109ce34ac677831306a232120a8c40b0ae20542252c86510da43dc3fa84a482a305442bec58f19dd054693b81f702a210642be858f195d15f64e187fb0b1e1fd468c8511070505460a883830a2249dc5c5415196fa2da41f58b8f106220e44338781108a270c82a8b97082e2dbc0a88b608acf14f42b345718a7a17642b3c1791506078c2b2c0d90abf126c0ea455d87d6514224dc1a50935156e0f1853f81b214fa0a8c40b03960ae421284f50d660b8c0a886530e4d155e359911889cf16f4273455581b200a22a8c6b302a1152e15c82da8a2b163c5ba44e78b7e346226fc31316c1126e0cd80288903139c39c4431a3ba06949894015881600520efc52503bd0bfe214829f0042100c359863105fe10c488c87b91fbe0b8a20fc41f28f510c6558851505ff10c414f80210bf2175c21486b3059e1e0c239840315620ebca1583d505ba08bc59884810a220bfa240ccc71952114468942ff85fe0e0a218c1fd004110a614f877900410bfe41887b7049e32ca173c12524160d92167c2050041089e21883b5267104669bb92b280430a7c01087770ba60b9a010c0211a5903be1858c5880432ac467a855b053e0b3c67a8ab101de04640108210823303bc35885db0c46116405f83130902089c5ae4021a22a0b8c329840d0d62446402582b9039a046421492a90042218c37d815b050e01ea167ccf5059e156c55842cf9562126c558855105fe0b3c28884de85ff0a7c359840d15620b8c15c91190d9e012c8e0830516620bfc212854a859f11cc167831318fe2d740648226893734742df851103ee2e745c985f7293e03fc41c80fd19121e0415c86cf060a1094667905507d60c6c659849b17f915468a485508a7f03a4014453983de0c1228bc59316fd0b3e57982cf1585139e33884b28017478c00544738b8616fc590429f9a5e2ac4239829f041e145a14fc473041e11cc558853f0a7233d418d84e715622cc45fe82ff0d9e51242a5829f073e333a2a5cd1d199e0e7c1c0453f8aaa2ac229cc20708e5139e0ff847289032c2c1898af288e72ac4240847309ce31541028b2d02e24fe465844e79562120423982050a7e316428585110a262cc486e8d1d1a16090c273449384862dfa247d1c303d911ce696853909020ffc558847300b207f45ce848f0a16144424944738a72120455884730a2b2ff41888c8888e707f45c98c8916620d7428a84730f8514e610284818a72084455884810a2f156c67a44819a5a2ac467a84810a72009418d8bfd173a0bfc2e086cf0efa2e4c24d85170bee144468e45178b82102c417883121ee219c0f694ab28de03f42a5869906062a0c6cb8d370dd1126e20582b902ee36641dc822f236a443414d835e89032ac424d85570a722ac428b83130636321c5ae8bb70b82179c93b8c7f0a2217dc418883910ce1e04a5583390e0a0e5497684808a2f14e45588cf118de2ddc1ae87c321ee219c4178cf116ee179c55885c10a2e524c2fb4539956207dc2aa91490a72156e18c8c588a7330cc585843f0a71155e60783131865155667a8551862632222a5c70d0e1632aa207c687081e))) (q (ReplayFast.packedGroup 6 0xffc2fa8439059a1b8c0fe932100b601d42b3426b81d21de413585130bea03a401780e30b1a0b342f783ff087207f4a70820517d2111c0b98f31267e5462223c6df0db2504491c91c484d717d4074802f01c6163416685ef087207f402d8279250a01d48ee41b58c2a448a071c0e3036e111c33380e280b7388402d81b481c700bc07485f508721de416680e30a161b742bf826b0acd15fe02d81fd1c4206d62fb883110ce06d49c48bbb09fa2d120dacbab09fa2ce2071c0e9004600bc02e85e10a262fa499b84390bde06d4798817324d648040d380e30afd178699b80e90872178c3aa85e08c3f03b406e84df093601e22f1cfc502523cea2f0cf5102523f522c6c1fd26010a6652694e70093164c2de402f8c7a03a41ff8433005e012403681fd036e468c8e680c1221a0b6c14c866b07a3189c0ea42e78e6a0e42024c02f01d210cc31e83ff0bea012429e820503fa1114166951d05ce069c0ea42e78bde520ca70853d0046112495c846d0182054e0ea81b125ba054c1344049805e03a431e83ff009207f42f786b52642196436c85fe850f4b4c15940bb8a861ce2024c0e907fe0124102868b0c3d012601780e9086618f41ff820503fa4ae406084450092069c1438659056645fc990825b05cd012607485f507fe18f4219802f040a07f495c80c10ef20b342f085ef29c2008c024849b25ba02ec31c42e789ea057a143c6df0d0615641704081824a4432024c445059a07542c686270d0619648bf402f810202ac011802f0102012404f809509be073c048402f81020124074863d050e02ac1ff81b70a7a10cc102809f037a0b9c2ce802e85cf027c90187330e6a057c331829923890a1e04080490c7a013a0d6d04323ae1a0c1e8404f8156027c04a81b7037a18d40d0846d009d054e01f933880df01bc87e4081809203a4219863d07fe054c04086b5088a50d40d682e70e661cd42ac807b05c20a1c06e86d9038a4f6c08d43338bde1122040c1530a3e03a431e804902a6020429e805d01ba157a0a9c04902a60bb60d381dc82a703a431e81530d160cca0a9c63d05da18f4074802300ba4cc40a94081801a08c4040952b055515661ed82bd071e13de399807a86671904040404980920ccc0db84478dba1552199c0490c7a0bb637286dd056609ae2f7850915524104135857685cf0e441c7832f04b2137a16cc22f05cd0b4616887b70bc50b4643387b7106a2be20a9c205078e0acc0a9861d2295054e102843307fe50e40408da3237e03cc168801f28f9012607484330c7a0ffc3bc80490d6a50d410282d901ba126c0a982ed012a1972176c5f501d21ad4a1a82d901ba126c1028779088a071416686250e4a062439984f682a71ad4a1a80dd0936054c04a81bd09be18d49c281a1066618920a9d43501ba126c0e28153290e08bc6d1884706e215ea16cc05d05be13b40559322809303a43bc84330c7a17d4334820505da012402080ab286646fc011932d057602dc22387251b3a156436a86d90466195a024c0490dbe0b6404042ed8cd203a410283c70ef218f42fa82ed008202ac0db9433004618d405b81a10ab317bc6ce86330a8607d2176c0e9040a19a4219863d0ab20bb433d4559878e18d40e281670e7a156233dc02301d21de431e83ff0bea066c1e385ef059a19ec8df80930c4e18ca33dd337287119ae1c887350cc519a602e8667836e284a331c1a107160cc410f415381da137c31a82ab00060b440a942ed895e12d4026868908e106a60d482ec8cbb06f417684de80930ffc10281a7038a012492891c5003e08bc0c441ab812606aa32dc5ef075214042619432806700cc2b046338bc203cc8df901c8b6f1fac2db82dc8c5718cc5de427984f20a3c3154571a57253849a542958eb615c43834281808e2b8213ec27d052a3d04140905a8cb301d403682b28c9f0ae41ff93490fd519160fe80e88c830acc2f783a90966439c29e90fd04d6478231ec43901d118ee8958b6928762e5a0a9c1cf02a518e631385b88c6b47242bd463389fa2d1a316c62d1e3a04bc7b1462d8252049c78a462b84ee3cba314c2e10c9e0b6a313c5b128a60f9a2dac5b5263916362a19453233a01ea0d0c68728bd03a607485f5042210f40d041df8b3e07520d0c5f503be03a42c682110342301a08ac5d7022906b60d681a909bd18962f781f50bfd188e0bf8fb28c43164c54f461f896a12cc37190e705be01348e2458d8bea03a4108843d0b1918662028dc68b1b17d4074821103be06842c646178ce212d22c6ca9901d217d42c6821085cb17bc172458d887a03a42fa858d042116a620a8b6e8b1b45240ef831b062616a42c68c7b0b4e2ef2267c5931a0107c61cf8b04834314944a181a10b4e133c50993130af64c242a181f106864472307c5db04c5182e2888b268c0f163c59544ab8b8612aa302c5c10b862c3a0efc0e90bea077c10845ff8976147c27f41df887a077a2e7c3cb2635077e07485f503be08422dbc04b2381077e2e785b71532068426781df0b3e183a2dbc5cf0b6e183c2cf84ce8b6f16dc0d081de8b6f45242c985b68b9f03a42fa821101d2173c8a4858f0b5100c62c980308bfb144427e45e399fe2c6c1278ca28bbf0c445ec45cf955e28b4540943b156d171e0e793dc8b8b0f2416d45bd9706021c66145b799ba16ae1898c7a8b53) (q (ReplayFast.packedGroup 6 0x1084019843b00b2507c20f81b90032108415c83ff005e0f42019c0e90002010c019404f85720972021c3ff05721ad416e835701da1b3c28f92a303de0934375811d039e0ba2019c0e90002108415c83ff005e00cc1d881a7040a13d4173815f088e4a8a019c0e9000200bc36791c7040a08c4223402f800e10e41ad4001805e03a402f8205176607f429e83ff0bde00cc20f8001076e05fc21d806507a60f5c1ec823d04760d8c04882e50e2e410c88e867108620754377846d031606dc28582f30b79000602180e907fe00cc20f85ef00be08140fe853d01fe075429291e10862069400081b30cea410c2b0912722fe15c2021c05f0a7a03a407980f901fd00ce2f780e900be08140278033076e040407d806f008602b404980290a4a038c32d937a806703a402f80ff0bf614f40ea8525034a06cc0719127006503fe0178620809f03a402f853d07760bb4079804f230605fc36f8618809f017c29e80e901e6013c07cc0ab0d160fa2079c5ef29fa0752027c0e903fa17bc02f8023089208141dd8167034211b4027948325720d6c21981fd0a7a0ffc0a9404f81d20eec2f7805f00461124027933707d10126433804880bf00bc1044043808a010c092919680bb48f41be857a80b7011c2384049a6160e12018c86305720a5c12a854b1b2e14fc133815e805f03a4017803100b6012400cc019052606e41ff841f0af6397c2f0824c80330a4c21082b907fe471c1b7867726660a5402c841f27c615ec00c947710c20f9a02dc03101d20304017829308420ae41ff8059083e06e41e8404981d200c401783ff283d00c601880e907fe016c0fe804900da1ad4990405b806200bc07483ff0c8a1ad402d943d2642147c6a2841f00e60174312854303a901762f786150c8e44749c092b280b7016c017803101d20ffc31684b10942135c270841f0bde49ac2e3861e80b700c40178d45006203a401783ff077601240fe948329c20ebc96986b5034218940d58543034a0752024c0310a3e2e12018c05d0bde03a40fe843100920814017805b2572538402f8a4d0061017e1ff86b30c620b8416f83d501f210ea018c05b01d207f4017804900ba17bc218858d040a4ae4a2283ff083e49ac5cc8031076e10ec13e83d5064500c60748205009201742f781fd0862016c1ff857125ba43f4018405b80ba17bc07481fd086200bc23c850b01e6016c02f40f3a67617e202fc62d017e08141ff805f076e10ec1e9932729d5017ea73859305a220c42fb85e717050126074820503fa00bca15841307aa17bc02e83ff085a012407e92b905b6443417080f3036e017c35986ef29ce142c2b290fd0c762e3a079c0e907fe08140fe802f28560f5402492b90c520b8488683bb083e03cc15986590f2e452c30e86b30e461d1a079c0e9040a07f4017942b07aa0ffc02492b905c217bc02e84310dc22934a22404980ba012402dc1b70aa901260748205005e0ffc20f805d0c5a0f1c02d873d0091016e2f791c920821422024c0e907760174102802f0c5a11142f781fd086250ac1ec83ff083e030415981670d0603cc10f84c30a8616e42dd80ff00b615e4258850b0316012207fc0e9040a07f42fa802f28560f641dd83ff083e18cc14c818b240606b42c98fcb18f603fc5c1405b8c62016ca1140bb817615ea166c0271eb50436343807a80bb017401780e907fe13e40fe94e1021a0b342c6806d2346473499086290da612b423881b703b90b36074805d03fa538427c83ff059a12d425786d30d0a11c499081a503b90b36074802f00ba04340fe84e70cde1a3416682052571139e074802f00ba04341ff841f25a607f4a7084f90de2487c2f08f3102ca2fa2086c3ff083e4b4c0fe94e1077610ec10283d523820b8436983e9036e159a02ec05d018200bc07483ff0bde043421d820507aa0f6436d86d31b5a0b84324804b03ea03cc2a184c3224e16e2086c05d005e1b6c0e184b080bb03a41ff802f083e17bc02e81b70af6139c2bb405d80ba49ac07481fd0afe142c2f08f31021a18aa2f0c1b90acf15ec27381d480bb17bc01780e907761b2c9cf823303ea150c02e81b70aed0176365820507d2452c1e385670dae01722dbc70707fe385421d457f805e12c22b3c3ff05c20f54a1544b1a88e04d40968f1c86ff44ec3b785d7277d00be07483ff005e0ae402c837f06ae1ad407682dd0962093469b851f24b912c6367802e87d30eec159425d84ba0fa403183e686ff03a4017842105720ffc06084b10762069c10284f505ce0dfc0af8446896303a401780c1040a0dfc22386d504631b8c21082b907fe16d41f382310b424c72118c20507fe016415c84210c4e17bc2dc84fb049a08c48e0801128ee15d2118c11d022e17bc02c842105720ffc16d823103de193c24d826704ae54a21bfc0e9254600ba173c25f05cd08c6008823106fd111e15c83ff0b6d030600380c108731a6436243e98662097c1f440338a7a00cc8f0405b8eb2175c8c7402f805e149402d42cd8c86503a135c6710af505ce3389040805f016c074802f02e601b407141738cce00ba071c5ef07fe07f421886d5264100be074805b005e17d407182cd02e61b642f781fd086105ce21c84b10f8a05ca071c0e900b600bc071851117e240fc0f340e38bea0b343bc857e80b703a43bc80e304d6142c074802f0b1a) (ReplayFast.packedGroup 6 0x188c537405382fe0edc9da90dd0a161c1492082690a0e19540298c3f090211b2252c20516c2179c3af8a21075e2bbc2c4829f0c462b4222bc5050bce163c53983af18fa081457893b50a2614c221cc589053d0f7620b854b16c2179c639841907e20d642c790f721de07b40c580fd0b12164c2528c8502fe14fc2aa83dd0872115c053805d072a11f457944398b260fc42e08ad112c231941ec910f20a90176726817f08ae029c29d85a700ba10e22aac17f075a115c63d43dd8b82179c1f8858f08320d6487b90ef03da32141ee8555087e302460280a7073e11f22aacaeb15ba0e7ca46453f882e45a2252c5930b120fc420c835921ee43bc0c5853f040606b401091750e0a52ac2528a4329e229ba29fc5890b1e080c0d6853e887301e421c43d980c20f640eb43dd8aaa0f7457984d718f1155603083f115de319c4b29055031a1fe43db803487bb14f40bf86230a0e319438283dc8a9732342a585891911152e08a858f190914fe5398319181903a60d387350af5017e0748d7500bd14c657b8c85038e31ea28dc45b1de61d9c83844f988121dca19ac70106690b66414817f080a0ee416c441783f6105a279c58919ad105e20b81fd152a104402c44eb80b22a52071c0e31971087e10f85fe890714449da40918a3e024410f85b4882f07ec20b401b81ce1ad45a7801a88cb1024241421f8d9612ec10f81f5018611949b144e7845e006a270cc590e5e30aa26bc5310485120e38e939c882f105c24184111b95134e2c48020898b164c2c78d0689070c4c20bc3f9082316240d643f9885a4aba1f3cb3518ba4ee455b43cb802200340d7437388220f9a1a2cf5109163d2a131cd27212d037e06f8e1c805700ac1c5426187aa0f6c1d9838a8127024c0f2c08f02eb14ac37940a38a561acc08080a302164e8489386c70d96098a074c3d5075a069c08083430ab2098404940658bae0fe2009c013041633e2009c1fb00ca02240098b6d085a01942698b951a3e33442e580e9073e05d40d9401383f60194009808981ce1af42ed83728027347c009842d01d20222009c01300c902262168065171202240f243278a6a50940fa93a101c1019662d820b00c90aee0538099243d019603282bb0a6a0a9215dc2bb19150c7e08293c683270f2c0c9416f865e05bc9a742bd8b22336215dc30b19f1019667c80651a3d09be18a830b1771091e5e3832717a508ee23384ea84330e9410c42238d6e183a0f2c6b303f62d945af8247075a13cc11786191aea0aec25640e980ca022426980e9081a1acc2958cb7083233441cf845504de34b405f810105be0b8411d8837012503a60748cb7122634a2074cc8b03ca069c65b80e9057907962c28d2c81130cdc044944d00ca080c2628e4507d61acc0f28b3304de105c05f87f905be1edc3f48223280a334469483450bae1c140cb42bd861e3002044c06509a602242624247861e2d0a044c41903ca0fac20686b3074a09bc20b80bf0ff20b843db82bd280a34a429585d7032e022436586eb0ce21a04a04831f1a1d019662d824709a633441cf806519a1091e26b84d318b6091c65b80391a52120c18a8c00890710943c582531a1e0d0c2c18d2c848f316c0688337074a0c5460080a50f160ecc12993d71a1e0aac3438ad5048e012c7c28f0509063e1a26bcdb51915134e1018b32898b07ec5ca4231877208c21a8c10b005108c61a8816d046112c6047802886a30ae41a844ad82da05ec014437583164bea192c32506e90d461a8805e810308bc1dc808089430aec9b54475873e246a1e0c3750782068222ac39f0499105e9fd842f082e2d7a10cc3a7178d085e10b821908a9111e11d80288673515419c42d787f60b5a210d4d722da1bc2116c3a71465089e069913a828f0ae421083ff0eb211d43bc85f90d6606cc0a386310f72169422385b728824fd41168226890f16742d0936c8893148c25744438c02421a21cc0a302950fe62068775246a4fd21ecc14f006906ae38683a503550f5e15f8028852b100c2eb93830ee21aac3508713052a02221e8c2bf07090f365ab830b16c10f0e1ed83cd06c50efe20a841916d508d611a82b4876b1a1c35f43af8a22146a1ccc3b50f710e4e3668bfe871f1b3c6d34385884a46b2027c003009d03e607c8b1086fb0444a0d436f8bee142c152c111252d051e20187b908420ae431882e303661acc1b793f5054a051a1b7c6b323a1004e009813903650c8e1fd85bf07850bfe1e6939485d3044416dc6cf0d850b56574830d14590a560fa829480df16fc03742d1819653e2157c0fd03160a662938a12828f051c3784297a31e07d40b986ee852b1a04377429396ae2a6c564427d81523ae2133c5d7073109762928442849b106c243423d88120fe202ec05d24d508e60e5946a846310149b040158772005210fc75b05a9073e20c85a8836710342ab41ad80020bfa05cc4250171030609180c083570fbc15741a188320e4a09dc4050275065e20686b30ee903ce389871901e5054e20b841916c104960008a6281ff0fc41f78b2481f32a6c61c40f383ea11e2074c6b3065213cc11783ab07aa0af4423838f0e6a02a2071ccbf10563082037c51b10561a742cc84d280cb105448d405f8146443202cce8d18e5010e2628196806708e40c7402f80820efa00ccad50965000607483ff0002))))) (q (q (q (ReplayFast.packedGroup 6 0x22e2f781bf037207542cf85430bc215ec05d81e3268e079c135859b0096022a0c3c18704030c54a4c41af832206820a0c027076e06e40a0816b8b12077414f414194ae2e0409fc58f17b1027692686730969009e04e85f5047609548cf821102ee17d411d8255013a467c108813f031e08ac19680fb16b64dc41a780d3004e09ca09fc09d0bea08ec12a813f02ee467c108413f813a17d411d8255038a062c0a0816b022a03ec3dc84f9042204fc161818f16b64dc4115871b0e2a034c1e983db02b60c0433982f309662f3459e8a4b010d05ae0d781418eb2095419491a904fa05049a1816b0421027612b809c816f080492640278ce6009c1668f40804f009c9779032804f0a240139048813b17d411d821102ee071414988c1013a384467185d91ae20f7c026849b016e463a04ec23b0bea0844149877d04aa1b3c2f7829d07b608741e986cf060219cc2ff809d0dd10a762f781771ab23ef452286f90ae90a4e2fa823b042205dc0e28293035f09541e58c4f07a60cac0d742938526095e2fa823b04aa095a149c329084a17d411d8255118208440bb8d590456338c9de829d0e42078c7de838528960bdc8b3933a850f0ca48d4827d095906be1e581af189e4cac03b82fa84fb07441e8425781f61ee20e0c06303810956203915881c7106c071423b83f608ea122cacd073e2b3a11dc1fd1286134a07cc0f919cd08d63b886e30ee9061e18b831b0b1e30c206bc2bf020a12fc06b80bc813703840148467030e026ca7a4223a58a080633c857a82af0acc15a825500c6055c159802904a2091412b88d90376151c13e411d8c22184c1114033822e047401941e586520e140018360835b167c3f64157813608d2092c3d727c503fe1fb85c303ad00ce0198251045502ee05d857681bf0ff41cc405f8a6a1024358939d0e361c540ad82c106061bac33980a88093175425d810b020e038411d8028800301241fd80010092014c20b805f040a082c6128ab108e62e7406f81570bfa1f0c62393e11641037e5aa8ac309062e1a02fc20b053d0006024805f0416105c02980df01fe081400085bf0bfa29ac00085bf0bfa0b5421f8ab681ff037c2f885bf0bfa082206fc20b01be0004102805c81bf081410585f10002037c41887b70525037e2df83830a22527202fc0490416014c02f80490002037c1028b27154e179c0ab87c30f6e4ee462640df894a0004104830d0505028e2c98c3c80bf0124029841700bd024e04c84b080bf082c5c58001094a5274186853080930124029805f01de0c3c5fe85a7050d024659794e91601017e0248cf480bb2e5c5ab843f1591012606f832700a6105c02e80910126028c0d6841d0b1e164c07f804900be0bb41878bf880930fbc2df85e7024a0c8c02490f70bee07b487784dd01fa062c3fc829920aa330a092cd2b0a4e344207fc5930b1e2c742938b2a80bf0eb41948405020208bc05284450402017a051d1690b26028c293830b1885028e20e85e701fe139c15740938202102405180930359028e08a858f014503fe2c9858f061630f2051c30b18a502460f282030b7e17f4957405d81be0c9c029841d0bce02441d480a301fe165c09281ad085e43dc0f690ef01fa062c02e84ce885f05fc3fb842f061e0e542ac822f0c3202946d1844524821a9434184368ab30d645f741258a06014a051c101024a028c281c30b18990496189830b02490ea61018313154d0c9e048857d022a529406f8053064e0ea42fe85030a4e15562c98cdc8a97164c58345038002288c549843f14bd0ea658483a90b26149c66943a98bce00045468503185d0c9e08a94a50406339c2fe8a94850b03ec12e41e5840606b206fc41700a60c9c1bd854b035a164c2938b82809310141f8883110720a1402440a38d66037c05184a103ca00a2049c6b30146037c04982e0864f105c5be42298f6e219c41a91fd126d024604880210a6a08a410195171a5e2cc412182878b26342a114c0210a6a102427c939d0e361c54a1280fb03ea04dc23c41db850e1bba048c32700a6024411481db020212942aa841d0bce139c0f680fd07521312273d4cb083a43dc18583590b1e3142141c58f18a502462f780910af9076e08084bb0a3e17bc20385dd21f205dc0f180db01d613fc24d86cb0e5615dc141932b0a86076a114c4bb0a3e17bc3ac840909f21ac42ed94252a1e4e7407d85c7009a1c54114806d016600a21f2c59319b50c9e20b8053064e00845bb830f06162d042738b54864f1294193409187ca02422abc5c10b862b1a193c101064e155628f81ad07ba006a193c3270a970c2c5ab45318b1e2d4a193c32716f6152c55f8515038e14c22a5c203000229b2193cb7d020210249ce87150e360c9c0008a308507101c2ee90f902ee078c06d828287bb14841ee437590ca21b487b878f03d60dd46aa453f814a062c9ea453180460cca157c1ed055e43ba293c53d0bde149c05384af08c2157c26181070a0114162908c0702020f7605383a9095e042c08383dc894b047c1f2c3e50665115e2f785210e5503d607a80b70471014e0298c6287f7082c0d643dd88be00a2029c3dd0416104420b854b07ba2d842f385c10ebe115c102805314b22b741fd85890b260a7c6048623181614449d8860c80a72d8422b85e70ebe129421f85890b260a7c29e805314e2) (ReplayFast.packedGroup 6 0x266019808707de170c20c80350bce015c2a48337014a055c23e825703920802019c08707de00d419b80570406152408081150012037c01981bb00c3170c20c85e701361fdc3fc87fb21ee1edc3fa90ef03da43c4a5f8a9b0bee03f4030814f017e0334062850b02d2052c3d48099011e13c401480d713c5026e18a80e517a900ce08a810107de170c20c85e7014a038c23e818b034a43bc3e190f70f6e20bc1e294bf153617dc05f850b0296041404d839f19910026019800881bf00d419b8057010e179c1018419022a037c877818b01c6170c2a4823706dd038e05293d481bf0fbc87b87f706b205ca043c057006a080c105808701be00240f48057006a080c10580df0072181404380090bce038c0b5843f03b200d419483ad084a20c417f8a7482d7082c01c8cfa81c700d41058c3881bf00d4101820b162200d410585e700ae170c06f818101c60a4c21f81d903020fdc2e1816a81c7175c204871d046a0a9206fc5c3006a0cdc10585e700ae14f408a80df0532038c1b741c990ca21b487b878f0391038e3b4854901c620ba06fc11501bd038e41880e3021f1edc0e0408780ae00d4101820b0bce05fc1dc80a5031a021c0878aff03d2106c08a81c5161e062c0f587c30a96219c7d9882b1611043e02b80350416080c1dc80a5031a021c2f385c3021e055c149843f03ae07662fb850b042e13ca0ebc3f70416152419b882f106243dc3db81d903ae0334062829903c50a4e2c48cf282af063405283b90eb21024414923514ce1b5436f86ab0e760f4c18f8156821f015c01a820b04060ee4052818d010e179c0bf8115038a062c08782930533106c660429383d643dc1e240e3905e20c487b886705ae07ac2ea80e2821f179c65f841b03d61f0c1f287b71f662a6c67240878bce05fc6108adf0302106c2e18115038a30dc0c581eb010e164c3e184dd021d06ee05e81ba830f0a4ca6584190bce0cdc0bf85491dde1c1412b8763017a061c43242578b12315a11bc293299620bc418883921ee1edc3c090ef046e53fc1d38ba6846f10642f381c106b1085e121858919c107a62c48b0a83c707b40f58061029e05a43d484f1132206444d541bb8b8210642f383c5030f070417840bd82fe1edc3df87f910de53fca558395030d0026080817f06520eb421291a9034e00241738eef038a1ccc38f8143013204f40dd807b00520c1434980bc839307ac0e0d0f70eae07240f6821707b106361dc832904a61a548d494790052041415f885a83031624619417395ce0394614410f985a3ecc6174035806a0a6c02b80351c2205fc01380db077214f46b8917500be01348e583932086478201ac11d087208ec2fa8211023a4bfc01a85e70bee142c1fe802707721ee408080570d9e03ec2da829c806b047421c88310f6e00d408e810f0b820f9a087c0570a7a20c443387b7023a05fc1f3882b021e1c142838aa727722c9a01ac11d0872047414985e7006a17dc02b817f0b2629ac62185111f66313201ac027077204742f3882f21ee00d414f817306521094129869523520e2ca3c802903160afca0c81e882e7370c6154035823a009c19b8057006631742a48c2b10621edc41790f70bce106c0f581ed12ae2ba4030818d0069036e20383b901b6000c965411d80ae1c740bf802707720da4533924107860f4c196832b046e056c29c410986322902075c3af16e5036e1dc840706521a5413e91a9030200a202fc10102ee101c87c85dd03c6036c075849b012a071202bc28300ae080c1048205063215f202bc28304ae015c11d8ac880af095c02b823b04e62e3408081c1063252740e784090d6204742ed939d0a6a017c38a810902b6038416086eb09de05cc05441c188120eb43ac828707121c5419493bd259646a421281a705ce07020e7c1cf16de11d45c5427388822df212bc60707ee09cc2c7821d895610642628aaf014e11f41d3839f04ae1e2c10e427380ae11042be4255945a2cc414c8b1c80671094019405780ae0a0a100c7530ec505ae41887b710ce1c243b240df841633ea02bc16b0c0e015c2c78d2a80af0fdc02b843f0b1e037c1008255098a10642f380a708fa0e541ba87531075095666f85052979037e105820880af048c12a85f500ae2c5406f877d071d037e58a80ab01f6037a02bc1230872048c12a816b095615f41fe83b90f720404262805701f505ae11d837a8067094c1a1402f895a0d7a013c02702d61d642048273055e05dc0c781c326860f4c1ed92cd005e00ca157c16b081208ec1bc916884e70ca41d6827282d7009c12a81b702d50a76199805714790a6e2c482ce852717042e18ae684ab095414982050af90a4e01384390202015c26240a38b1e028a02bc5ef0142025c0f7870300ae03da144c23b16ad09ce143921884d70d84001828684ab009c12a817704e609aca4c83150ed909ae135825502ee009c139c1c31dde1c7c708822b00820a6a135c31b0632163c5d14255885a080611d9168830f1c14777414185a2531c5a8413fa9960682045c51100dd009e01383b7047617d412a82110282061c08a8201027e301c1d680fb011508060a08187022a09ac1008115063609ae2c78ba30632293a12bc58f17f108762c78ccc830f009c1db84d28283009c0dc816b004e0edc2fa877d028208ec1088255075a10e40458187180d)) (q (ReplayFast.packedGroup 6 0x1bc0108b7116f6099c3ac80f5031d00fe8ba8d71007e112c26884b90471035e02b805f152902f602f857c81370c5c5ef408780be0264673405f81be015c04d85e700be16fc05e85890042035c04385f70a2252641768a5c81af0fac06b40bd80be02f206fc05f0132313206bc5bf0832179c1cb855d03421fdc3fd818b21ee1fd40f685f701fa142c509409b81c6017e02f809b00ae0c6400480d70b461fdc87b90ef0316077410440d786322a0204cc0330132163c677839d0aa90266019809901ae0e7409f40d78506026618c80330396026408f809b80ae134a04cc0570411017e02b80350211015e101803381f200cc02b80fd01d6170c06b809b0222037c2f3800901321ed487b81ed083a156a019c0570222035c04d803300bd035e01a916901d6026c02b80fd022205042f3857d094a046c08a81ed0f86035c1148cf28283026c01a8b7c82371d64199804909e5045620e8c7280931484083810b0092046c22d85412285041628f938a81f300d48b440eb9622026e01a85f50422015c04d85e701fa10640f690f70fee044407589c3017903ae20c830b1386014a071c03516ad026e08a811100ad01760cc816e80af00d42fa821100ae017404d8b110b86037e01a93a701f2339c3db88310bee143466e80a38a4e162467a4033806a4e9c5a68b5901462dcc01985f70a1a2dc429394908137015c02e84a509e614d4082405785b6037c02e80e30a4e050402b80eb1826014c01a8153013505062818c8081c70b6c071830b027f164c621411d8b26327208ac035079903be5a58b63087e2d9a06fc53500ba037c0778105814e03fe22d84ae81df038c25280eb8b1203ba071c59318f5037e29a929681af33ec26b858719b903361998d0a818b164c58e40a38b8616fc560405d80ba15f202fc0350a29017602f860700ba02f41f78419074a11f405380a2817b002460f405d80ba181a04dc3a5123501762c7805d07de0872043c419010d026604c8c31280a305204cca9b01fe337c0b18c90810f20e43c089c280bf00d41bd4039959200d60fe8039006a07ec21e8020806b07dc0fd803500be021c048ca6b0a223132043c05f006a021c28883192259021e0fd8035010e00245538a8103fa2a5454d830b0f6e29e43fc8ef70aba2a2a043c1fb006a017c3058a2c80bf021c02f80350bca07ec045c5c3001229ac6268c1f07c617da043cae900bf179402f81fd03f6021c516405fa76a170c01a81fb0bee20c43db8264806b00e401a850b012100d60fe80990b86179402f85f710721e040458009183e15a461c80e506360c4c4e18c2b1752304c209819f28ce094c01a82610dfe1cdc366830081332ba4045c1fd0116142c01c8091839a17cc10f408b80be17949da808786322c4202fc1fb14d607f40fd8a950616479453c403da02615b48604039807207f401e805f19dd00f64a1803d03fa52f2030c3190626303202fcc5300bb0c2c642403d807200f418c8c52807b00e40fd8aae807307ec01c803d03fa13aa01cc1fb007237841fc403983f610b401c405795d20c2c57b403d83fa00e62c08943004100d61d99390806720c43db830b29dd002619b80090b120002013c7c121c90026019823b004e080c5648057004e0174004818d006a00e401e80330476017c21f80610a6a16242c9849280c30c5459f405f862a2d1202ec035007200f402b8027006605fc11d805d16de0fbc2e1841501ca0e7c48d87f90562219c05f858917222e1c29a851b0a2d017602b853d007200f42e18027006608ec5b780e50ff22e5c24382d6807308ec019803d00ae00e408a805d08ca073a02ec58916a9009e01e842d09a601740138057007a047429e83b9085a05fc2fa85d91c2245d402f8ab90e3e1c5c0ad877d1b4d017611d803d0bea1f5201ec03300ae08ec01e820b04062d3455f827316f610fc5b9949102fe3ecc2c98b70807b00f408e8438807b015c01e84a50476015c019805d022a01841028a3716f64e9c0754061958e287c56081410115017655d8205169900f602b84a503a6015c08a8033047601745c54035851200ce01a80870066018401e818d04060c5456d403d80ae00d410180330132026c05e808700c210640bf85930b122c0458b80910d3200f4066409b806a015c101803302fe164c04d8fb31639026e043841900c200d410180330132026c06280cd062a2b32066c39f1afe1a7459340c5862a2b6204dc057006a00cc04c80870136018205ec589165d026e1f684190406179c071818b21de068487b835903e10266043806107da00d402b85e702fe102438e8829246a04540ab86d508323bbc1348395187e4feca6083670fee0f4c87b848e80c300d41018ae90067021c19b8057006a080c2a483ef013200cc01c818d037600d4019818d00ae00e404c8087062a300a019c0990066021c1f78035066e015c1018549017a03140dd8549066e026c03087f706423932062c057006a021c0198099017a0fbc20c80c4817b055c05e83c521ee14fc87740bd8b86179c0bf80e3031643bc3e190f70f6e20bca5f8a9b0bee02fc28580bd2816162468440bd9992115468d40998066021c1f785c308320cdc02b80350406179c2a48099019a061c12b839529fe04fc3fb80bd0381033604383ef083200d402b80c582fe1c7491a84651dde09a41ca82bb08f9) (q (ReplayFast.packedGroup 6 0x54e10681fb0002004c0878b33000251640d58d30828f28cc06bc4190b9a0fbc1a581a101ae1fda0a0c7f7069504fe10380fa8277000415e8cea82371b4c98941158002395a084c0010e4a098a07dc019027503d60008c351d0a2a42051c0011cc6028a079c313074a014a077c5e3025a04d478b40a38002028a06ac00114fa0e9454840a3952229a41858a768033081400c404f809e2fdc3868bc4809f1c2c3878bc88033081c00080ef0efa035415c8009059e0d0402786cf289a03cc6938725212e0ef40c2831d01460f4c00c830081e714f4541855e81df035400482cf05fa0ae420583410aa21acc17186cf27ea0c1c329831d03ba1c9c37d80a281b70c4c06c40d581be0364012c0010339002610281f7000200241038171000200241038025022a035406d8a91147e03bc20c832901160eb46718a53045a2aaa06ac001004a0024103840701b60ae40fb80d501e60452077c00102122a42012c009040e05dc19b80db0ebe1d640fb818f01de009407a832901160eb411540f580020024103875f03ee03e43ac802514d20fb407d40258012081c07c80db039644142c280f48013081c004802503ee08140008c8f16ca06442f4872f192e51341e04025800200241028c970002002453e811b1bc9002610280db0012009409dc0d901be0c6408ec00118b50026004870d0002036400483f503ee51641d28f7d0b92347a08dc04f01b503660008cf8801307dc00080df001247bc67c40098002036c0e5840b057234c45ca85510d660b8c0d9852d27ea08cc06c800919a104560008422821f000465b40f381e605c4084c00107e203ee51f8a890bd20e7c0d740f9800205c207ac00102ee28fc5598a8915560b640c7839f0e5e0c9411e40f3800210d2077c001152205c464b40eb80024f9206dc20701b6038e0008c8a81b7081c06d831301bf000455a40db8002081c1028cf881ab072c0bb83ad2596000c1c240d38e0a0792027c40b0396013a004c2b9084a13d40ad8008809f0d0436780098572109427a912504be013c0af82dc800300042088008818b07440904091880a0eb413e809106524b2c8d48446814f02fc1ab40a389364e1c0144089822205f2043c72f1981004600883dc80030ba4000401180220262000c20b0146021c2c480011935021e06a80890146021c29d80a7018a10041d38589000250fc5e540a38112021c06280d5014e163c06980a319dd034e1d284008113082c04481fb01a62da2044c08901aa03142c781fb01b6149c5c740db96fa054c0d5858917210226105800901aa029c04481fb050a2da2044c0d503f62df4004808903f60314359853b014e170c1d281530562162405f82df01b6149c5c940dba1ce12ba06bc10f0ff10356174820b0b2603540fd8cdd1706344417c80d681ab164c062800903f633745c181530a56035406bc0d3194903562f383ef0b1e0e946838cd50bae03f40798196818b080c1058b1101aa10642f380c5014e11ec004812301b62bf42d380fb15b609741d38b3507e2035a06dc0d50832179c062847b02460fac1d280d78b1233540d080fd0316095206ac1fb1591006e35a91630035034e2c48000819b0eb409d40bd806a0d4204cc5450abd02461d6828680b3378402c408b82ee036a00dc5350035021e20c811480eb100c8cf406f8216115a02fcc25028d014e0298c6080030cdc000405782b20cd201ac0d5094100ce2f7843080631034a274019881600c2004c00900ae00cc0378205006a2d5c2f38086801301d400c85e700be015c037800901164ee49da85110f6a43dc2c4829f03ba062c0d381eb0836332a045c00900de015c02f8ab7087e2a9a037c05700ea00cc612809880bf0064019805700be01bc10285e7145a0ebc593406f80ea017c02b875f0131017e0198205166a0026004803300ea1de42928294801300642f380750012015c02f8593153e4ee49da87bf0a2221bc0378d110116444c08e408b80461624066406f80ea008c02b859300be00642f38033153e4ed49dc87b521ee0d74288850b018e08142018779184a175c3b8938301ee31d4389871901a6367c2c4941f062e0a5c5f6405f80ae00642f3803300ea081402f875f00de28941d78099162501be02f85c10ebe015c00c85e7006601d4102800900de20c4433882715f901be2fb85130a1a161c0458a2680bf015c00c8033040a164c5128b1b08061de46128b130b7e017ca0f831725b500e67dd80048033015c048801900de00cc10280350aae00e405e882710da1e3c9dc8a40817b006401a8b968133129421c40398066081401c406f806601d4102803500122af45b381c701dd006603a80910066002420187790bae1dc49c1871301a61a0403783bb0156006415a406f80ae00cc03a8205006a309451d80f701221de403785d7080600249b98f7f044a2d1a048c0350b262e0a045c4a5053d01d603a8282810f2ba4048808a80eb00cc102858f006600d40048b8f00ea021c59593b90f7e21bc65791131a55021e61285e716564ed42888d1880eb015c104406f81ee002451a94c716c614942888fae80bf2bb493a84fc80af082c019403f80ea0272019c05f187200cc0048057017a05e403785e7010e16fc06b80cb0a2217dc41888190b1200fc010406f806602f40bc805700be026401a8b73146e032c28885890b26) (ReplayFast.packedGroup 6 0x10a203cc07909bd03e63bc806481e7019410280bf0ef20a32077c6b5286901e60d1809504b201e2065c3bb0572032c42d869504a6059c0f740cb840a082c02940bf8416044a032c05f040a048c1ff841f00a5017e10580de80a707f4018c15902be08f406f80f9021e14b42288233046e0054889886d0f1e129444581848037100c20f40198eee07ca00ac181033e048c00a80f901961034359801900361de42fd805f1aee00c438283d508760e540328053062207ac12383470375014e12b814b00a501960d78311031d006e0cf81230302005400d80f901960064359840d051203cc0d982e3057202fc1e39441009601949fa91c1024a065c20985bb02220ac418d81ae8197047418b81c080eb081409f401b8302067c0918c2502f6067c0c08015003630948b5401b984a048c22c80f4802b06040cf8015003607dc09184590be604149ec401b833e048c0c08015184a063200ac015033e048c03a83b90776006a03ac19f0302005409c820501de032c09180f701f201d43bc8f93037e0c34104839b0451032e09180ca81df067c0c08015027203e4201877908760f5403a82050eb2048c2fd85f90d66086c31882e10b3e16742d0837f28460f1c8e69441032a452c87380f902c603ba0dfc2570736014a077c26d01de06fc153863701d63fb483d90592122198412041bf82523d02077cfc901d618dc1f480ef0db6142209cc123031900560cf812303fa00940108009027205640fe8287024600541c08184834314bc0559426833f06040cec01301bd066610f83190451045612a8319041103d608a80f4819703240658200831b03e400d41878c2a0ada0bdc0f9027d032e065826301a2071a065c0cb018e072a0bad16d2a5d0436341810c82db180498941538ebe0a5476840c98192032c574402583fe009409c414b88a208e209cc1fd01b100960fd80df1286009208cc1fb01bd044e07c80de8223087c0e9825508a208ea085c21f03a608eca1d822a81f745c479e846a81e70a0c1328271061e0682073c3ab08a5035606a849f093a12147a640d5868a128c24690b8819f0d5484240cd8ad615b480b40c5a0ae09d40bb40bd8e5e2f5a054d0772112132c7c640a3875a306a046c08719e9022e194826b26b5020628e85d10232203203ec1cd0189018e2e892b280ab033c03183e1079e001c34c8d6c809316b42d981d1093615da01ac311062e038c02f811c805f4fe40f8401b81f6084200ac0d9002a0a141cf80f904e5005606c801501f6035410c83950422006c079401581b20ca407c83a7034200bc00a808b014500be07c80d9074e06841948395038e2304108842710b2217412d82710616085c202822f1aa24674965870501520574768819c80371094129819f28ce5074130833102264dd4207815a8023082c06c8013030207ec0af80110406006c0ac8405006a01240718055047a0ca418781c1014a08bc39e8259005d015607290950ff1012600d840500220444118833904fa0234066401184160ba4101801102a60eb41ca81fb0772012402a807d061e095a03ec07d061e063203ec07d061e099a03ec24d061e063a02ac18b045a095411a81910e5e092c3f787c71b8501260f681af03c6076422a81d6802306e4008852b0bde284c2bb93130a8a150c05e823f03e9004629581b9037e070c10582030022012408d82df0272284a024c52b096a004c024877d0de1012629580130d32012405f807d02ca061c30481ce809317bc01a85cf02ea4e14014805521fa535a008c0110037080c105815280230a6401a80e70296148400d80490416042c088816d080a0d6c0fd801308be1174128802902f60a6c522803501ce052c085801b08be00a400984050a4205b4024825103f60d6c088820b08ba05ec14d829d03320d8c00880d901021bdc13e80eb0efa426214ed53729650a6e1d681b92966167c921842b05a505ee1b3835f03721c842a394b2829714840a581b701264804a59416d806a05ec0b68093017a052a14cc0e70d6a14d427642978952011c237400180023ba210cc0010431091e000824684df000413740138002004a14ac0011a4d0a36000828c85270004156428980024fda143c001285d0a16000944c85070004714427f80022db213ec0011eed09ce0008a8884e3000453b426980023042133c00116bd09960008a9084c70004552425f8002165212ec0010a31095e0008c6884ab000465e423d8002334211dc00119d508e60008c82846f00046944235800233c2119c0011a5908b60008b788457000467b422980023072112c0011959087e0008c96843b000465a4217800229a2104c001184d08060008c4883e3000461a41ed80022fea0f5c001178d07a60008ba483c700045a141d980022f4a0ebc00117b5074e0008b0c839f000458c41cb80022c8a0e3c001145507060008c00837700045fa41af80022b5a0d0c00114a506760008ab2831f000457a418d8002321a0c5c00118e1061e0008d0c830b000468f4181800234c20bfc0011a1d05f605d86cb262505e6145827f204905de836904704e2423a0b9c6af28c504de0598137286505c637786ed09820ed20b7d17100a213520b5c75b0eba01ea0b4c1691596032c5694169818e03245d04163800233441cd8cb682bf00045ca415980022cca0a9c15301b1055e0008b6d0355)))) (q (q (ReplayFast.packedGroup 6 0xc017857b0042021c291803d02663dc42b68fa481b73c4c7ab812f1f59021e05e831b010d026604c80818166000c1038015005e048c04080f11a82148c35a80db24ba0484066c06d012102060018d410a46081c09180ed02061b7c0404099800600bc0918207026e049a01fc0030a1602c401f8099005e048c07f84af08c20baa01fc50b014e04d409980b1005e00fc781827701990266001802f0a1602646a084b501b71b641a64099825a142c001820701b604a40af8137029a4a5c04c415f8a16036c09480150266048c0db81bd1ed63d940af809903922e3c3678191262600820afc54d0a9e3e141408f8e829b06f47dc854d0a9e3f0c1408fc68253000c103802f024602c40538127a382013422440db819a0c6c1d08cc0819b2f7c1cf8bd681630334048407794261cea025c1b700ee0272017c02f009602c400d80150246033498086cf036e4c4c067c15f0041033600193372561012e01780b10096006c0018123019a033c7a581251e8a191c346866f0ce23d5c2b580210bd60532067c12f02963e82066c135026604e4784402f81620244058804b024603340cc919b008e00ba066c12d024e3e840a08fa6805f070c06680b10096000c00d8207002a048c0db80cf03324c04367802f0ddd033e096812700a500be09186eb005e4c0423c402f824604a426d801d24fe05b40b4873b005e072c0c08fa2819b02c4025801b024602440e192c500e219e40568047036e02dc01080cd019e06041488133017a036c860412985720c0c18083530b8902c629480028097000c29481290246000c103801503ae4ae407b91c1009a012c0e980c7280e02c40018123002a04a410381d70bda074c07b92b92382012c02680c7280e076430186d32941076606386df0161075e091812903a6000c28e8d41069a1b6404841d38082466a094c003040e048c0948041015a0e8c1e3419983323f5409c8fd2833303540a08fd08253000c1038129033107367ad81411e9d04a60968129024614a40e68f45039f04947a541cd809a04520ccc003033204d4294814b1fa1066600185291e3604e478c4181828205fc7ca40539f2e05fc7d3401b841e000e0ca81230006081402940038246044c0ca8003040a006c0ac81990302437408e401b8ef2006a0ccc10f0e1a0602004c009059d022e202808a82a305440cc81cd039e1c3c5ec41cfa69a2e020e6cbc106324d345cd419982a20c6c18b81990e1e4d3460a4199862e0c6c9a68c30832b048c00a818c82a3013c18d8150822b17b4395928b2349036e0a0812521650266091819506260c6c5da406180c230c41868c6c802b07fc00a408d9f1e1d547d84015802a038c0fe80da802b07fc00a402f811a0c6427040158246044c03a81fd01320bd400a9149022a06640178319082a06ac574402f805e074a04cc1fd229202620e5c1251f3907265e7831b1975071e02e812a819f0d242b680ce837f14dc00c41bb841e037a0d9d0bb024a42a20d7c7051a2a013a0d1c047004d065e0cb8139024a42b20cbd0a301e642fa0cacc6d0bbe2a3a0c7c47b0cfd062e23d825e830f11ec12e418588f611da01ac499006905fe24b803482f7143c01a41678b2200d20b2c44f0069058e24f803482bf162c01a414b891a00d20a0c48b006904fe24480348273121401a412588fe00d208fc4a30069035624e8034819b033406a405980b24aba07ac5250901026609180f481170eb4045401f803e0262082c647052d01d6101807481fb17340e44033804a00ca07cc16b067d03ce248803481df075c0c5830903e103961378269061e07a206ad0110ade431a065c1ad234213bc2bc84bd09ed029e053951a818f059425b8034818713348dd40bf8406037a05cc6ad018605aca3640a7826a04bc7c44091896a035401a407981523e142648f8880cb113401ac079006a337202ac5eb0eee1eaa01ac0a7153e16ac01a817f0632031a01acc43017205fc5c1803500ca4d3458e8ca5083206ac688403582fe00d405c8b8302fe015401181010122330c05f934d1a2102fe20c805502fe03941cf87f9146602fa063c20d153d02fe0f08d06817307fc0bf40a7841a05fa03ec07d21be1d24874407d8e9e1d14870405582fe07fc685807919ba2e0c0328b1d00aa1154661405580f233745c1841902fe083454f8d0b06362fa41d9831318f6015491b80a680ab01e466e8d0b1706019458e817f041a2a7c03e831b17d20ecc05f83a5194a0ca429982530d2a02e492b8a61235251e40c38c43036e01540148db927ae0aac15f8d11246245840f240bf99ba10641898c7b014e43dc0a040a79b8250846ed407d87de106468085ab0c1a1ed487b86cf1b86376c66180fd084a4e8c8a28be9062a310a03cc20f02fd0196103817e80bb167c6dd405781922c7c0638c44806b081c58e403180ae0dca013c46d211a11aa001c0030416037c01380350301009e1028159017e043c013820b01be444c436878f049e20d40538184804f082c00180df0622038a001c1c1017e081410580df00ca043c0ac8003030a093c3df886f0ef2444c0c04003840a07f4105803100ca081405f8159021e0fcc06580e303fa057c10580df08660eec1ff80ef01e6017407c81810b9a01e401381a304b235d432c838b0722000c338833106661cda013d32100fa1a6408f8765004e) (q (ReplayFast.packedGroup 6 0x19c48fb8371017606e40db81a5007e00d43a9819680f701842ba904100ba1b6498e40378032040400380610d0202ec0b581b9036e0694257803f0aea41042d9805d0a8600dc36c807b07861a5a01fc0610ae60dc41b290e7007e457a03bc02500c206c42bd8671017500960d380250145007600e808300ee0b940ee8671034e410a00ec53d0039020e0d881dc807f00fc0e89116803b07540db8090800f020c0db811b000e00cc00e406d8a7a026a022c013017500760098083036e01840be4007810606dc059805900be1a6403080470c9a01b402286df000e07743ed847126aa1ad426c80ab0af60a8405c86790e6a007400a8a568107021c05e809100c21b7c0418073084102f603084b50dbe1b4ca508044806b00d407981631e71021e06386df2a2a021a059c1b90236070c25a81c30122070c03086df0da6020c0398175010d02c60588fab025e3d52058c13502663c42015c0f7016a43ca000c02b000102a605e800080c7018c00040a783460002051c1c7000102860df800081374aac000409385de0002047c1af0001015602a800080bb01740004027804e000200cc01900010236221800081130e8c00040838292000203bcd15000101ce3d5800080df2034000406d90be0002030c5eb0001017e106800080b3083c000404b83fe0002024c51d00010116301800080831804000403f8ba2000201ec16719bd00ce2718000802300fc000400383f20a3c09840018006017c06c800301be0044000842d0006037c020806d0239000601e842d01520004020803302b206ac025810e8083000c06f8011008201142f78003033a1df401e80df0022012402c80d900e6047202cc00301be14ac0ce86cf02e24db2024c0f50046000c06f80a50a5602a4044820300de0ccc0538101077203840c1810703b600a49cb9478808b000c0ce877d01be0044075873b0a56436c02280418006010406f40458006037c13680a51ebe011409f90cc808b061c987808280830ba403b403d8006067a019c003017d00ae2a2812a804b004c0d386d90a4a4c4a009c0130a52012400681a7002600f402c81c3013e06f402380450082454403080930eee0094194836501460f24202802b241e4972012c0590386012404f809300c20104022803d0026083c01281a700660b7c36a816c80671c9406d8033011e29ac164808c8127018400981a70165018600985ef00c10206050817902ed016600985ef00b20186040860280b3004c0d380b30121012600981a70092017402c931314261b64066405980b20eb419481a70126298400980e900921514014805d0a8600f41078025016203bc04881bd0186039c3fe87210c96018c04d80c502ce0182049c01300b20eb402485450052017401e80250bde069c05681c50126031c059c6d902d9024e1d6816f26324c8c07d80b3071a28e48ca917c80b301242a28029002601742a185af041e009402c86d91b3a088407786df01665044a6f4059807a01242a280290026016426a80b30745023e82380d50009016601e8049004a11ac06380ad0026031c2a1820f00ea00940d3931314261b3c0fa813702e60162024c013034e04aa01ec1a71c0e004a012c20d0027069c00981c30092009404780a5007a06f40a1813d0352024c381937b07aa00aa01ec0250bde0f6c19780930986041c9b581450a01009606f80250319004e17680f1034e03940e2815d007a01d40ac8013041603fc025823b260a08aa07fc15902a6042408583a5043903961d883b3007a004409d82e901c903c601e820b00261df2071c163027203cc7a1404f809e1ddc05480e281df1b6436f8043021903b6840810520e501d6101807481c71df4009821081b7054453f40c5954e29ac34e8167155902c620480b081870eb410681bd07120d941e490a50685028e1d683290186069c05192cb041a1804852839100323ef2061c5eb034e43f2058c777016102f60d6812a816f14ac294803c8163174c11340a980060462053c159014e055c08840a7850a087c112827f14650286062903080eb081c0898074813706cc0798139213d00d683a80351e75026604c8f450296426a04cc035039d01e605480c300f1021e04390af02c63d22043c0f3006a3d62040c1a703bd01de07280ee80e70c2c071406d86fa0c540e0404b8226012c185831501c60df40e0404b823a00440ca80de8093082c01e403f812218040e6814b1e9e047c864403d8006037a01bc553298500ce017809b187200be18c831b175100560178123002a000c01b803d00ee00fca7085ed0e7606d4024803302fa13ec33a86c701f2217c5f2403f80ee00f401b8003005e1cec2f5806d0096045c00f8617089201cc82180bb0372066c24d81b1007e09e4053915f08c20d940028151058a0cf47f9401f8142007c04b40738e7617ac30b84490176013424d406d8e7601b40398617017501de0018523005d012e8a680b6807b00dc001802f0a4602c40db8076806f000c017803d006e148c0434037806e045c001802f0a4600f41038123036e06e4025803f04f2026401080bd01b6020409340998bda148c24d91e10892410427f854308c6056a01bc03d0006005401781230a6e026401b803323c201740db903e813300bc0018537007a021e0db80b0807b000c091802f0a46081c01e80990162028408a403d8246) (ReplayFast.packedGroup 6 0x1c18d858517f10006000805900be0082003c05f001a002c55385c9000e000c000800900b22a54516804b148209ec21f8a810b4e29aa005c007000606840054007800e2adc008800f154e17240008009009628b452b8a4104f60e9c2f48419028d004602c8a94801f016454a800d0006012c00080090a4a28b45208a570832090c1d38a33155d003655b80078126000a002c0f500070164000805f019d00060018005001a0124000801d000e0134a908010800f0034024800700dd00360028003001a12548b6801308d206d40168091008201f2002c0b700060004002400d816e0072001c003000206e429281d5262612d436c805c80070184007800300e61b640f340038a4a0004257800f0d0a149400e868b0002017c00c847121ce0094006804d00a23cfc39281a7013a000c04780b114ad003e000950a80171614557400581c60262000c005001e06dc0ee80310002025c005801f003607542a185b30b6204142bd801704464b441c382bf28ba1d543a990c4802f1d54831400b801e017c0028047037a00ac2b481bd036e003c00281dd020a006c00f8023004e002c0ea8543000215ec03a8059094e025c057875520ca400c00b8665223a41aa00bc14f00d2005c528880f1026208c0c5839f07422464122816109d1009e3aa8fe08017008c00f801b036e001400781d50a86167c0ee8105000215ec0e181bd00ea01642b4801303261cd42538097000e028c0578027259651840058fe11fba3f8c145804e804f195461f90e701ba032a005c19306d64b2ca3087550015008e00f81b7000a003c0ea85430b6616c42bd81dd020a000402381bd010a01c411192d1070e00a41b582bf015e51743aa856900161d4c7fa400b80161d4c823400b80161d4c80a400b80d2053c005401780d2005a00fc1b7000a003c000801f012e02bc00d81d50b660774082857b0896070c0de8569004603b48298fe920120214111814f00d240b41b5800ba08a084c01d800a804706dc002800f0002007c04b801b03aa150c2d985b10af607740e18023209e088c9688387057e51743a79082804706dc002800f003e129c0038001012e006c0ea85b30b5e167c2bd81dd038606f42b4865f0046088c1b5802705021d3c845900b1fd62944034928e804f4b4433c806108ba03e436480428047129c800905100d21d3c82b8281098e0a4a00fc01b001e06dc00281dd020a070c0098223209e0504829401b836e003c0ee81050386006c011801f027205040469092803f008c00d866d00d608540db8005001e077408280010af6070c0de8569094e025c0c28007101e204c411818b003e009c804401f8ad219b40358185102a210c2538249020a1d3c00f828100b6439c040862f031d007e03584c708ba007c14990ce804f02bc0828fe9029e153c274908f00760a0405480272059008e00d866d00d606dc00785690062061440b87df0ea61d542b181dd020a15ec01190148063003c02f8005008e06f4015401b801e017c0028047037a006c015c0a72336022200dc01b001e06dc00281dd020a00040de84a7012e001c0158755202100ae05784a7042a0774082856900ce0db43aa8ff1029e41143d8875309d2431401d8281015240e4013c0dd187d006e0db800f0af60774023844b038606f47f2900501da006c3a790830047194400fc0a12279006e99187fd2052420c13a807e801f02dc0db9313036e0184007801f0d960112007c1b700be001400780a30db200ca00bc14f23ea0612007c00f002e02b2002c0050156004c04a809f038606f403a804b00b2018402a8049003a001c011801b08de4c8c19d87fd036a0d9431b8545035a00a405a80dd0062041492e842a8037001c0318005816e06f4055809f004e01b400981c300ea012c02c801b000a00dc01a8025007a059c662839f005641d201ac06d007a0efc00c8034806f06f4055809f004e01b400d80050026070c03a804b00b2017c00c803d01e603541df8037006b059c01a4037800e01b4012861901ee3e640b38056806b345c58f81ab194d006e0de80ab013e009c0e1807500b2017c553801b00322a9c036801301e600d43928a7f006e41e201ac007004a186407b8034803706f403680ab0026070c02c805f003641d401bc167150a0e7c547403581e6035485884cd1f31006e052800500ea02ac0328a29098e00b4003801b01ee299401c80d109ca014a00dc0a50156004c5428075000e00d416f801b286500d615182a7045e29ec015839703762a3a015c17f210d006e05a80751452001c01582dd14f60ffc2068a8f06ee2ab2002c0ab098e00b4052809f04da001c03a817b006a0a9c1548005042600dc0b2801b058e0b7c30d9441286604dc05a802b0f9202bc16e8189081a00fc7e28fe7036e0554803403f8ea61c940cb401b815601d4003826d013e0294263802d02f600d415382a9006e019400980f7007201e4611801b073e30c201bc4c720ea00dc7cb82df019100de85480050596084ca209433026e00ac0578fcf03123fbc01d8d4d036e1f240aa900e806b02ac01b84c7005a00d40098077007e02ac0bd863f05461d5483a4077815605fa01fc6cf253100d605584c7005a05ec0558035214d00de00386ea806b049485c402580c2009403b80350c2239240dc80ba806b006403b802502020074030803700f6))) (q (ReplayFast.packedGroup 2 0x245884003800601640498cfa8013000c02c85250002090c2c28cee800b000c049800b000a0022005c0050002001c18d804b168e000c02c8001000e01d418d8015005e152418985250bd210646018adb0356002c1ca80d6801710642a483ef177a300c0d582b9048603f45e580c11076101406940098002) (q (ReplayFast.packedGroup 1 0x2c00180750246547c67388350f6a1efc87b886f21ca370c6398cc1087e20ec8898c390e0a022c64d400b80b201d40028b108013001402c80750006) (ReplayFast.packedGroup 0 0x9601640028b7d0012001402c8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37341 : (runProg 6 (evenMask 217) (s37341,get4 s37341 0) p37341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h24 h44 h60 h63 h64 h76 h80 h99 h103 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s37341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7321,(R u1 Z3 1)⟩,⟨(R u80 Z812 80),Z4674,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1529 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2481 80),Z6270,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨Z160,Z3991,(R Z7699 u99 99),Z160⟩,⟨Z999,(R (R Z4837 u63 63) u127 127),Z999,Z999⟩,⟨Z1821,(R (R Z5558 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u120 Z2660 120),Z6538,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z321,Z4246,Z321,Z321⟩,⟨(R Z1196 u88 88),Z5132,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5760 u63 63) u127 127),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2939 113),Z6713,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,Z4432,Z502,Z502⟩,⟨Z1396,Z5275,Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6060,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3318,Z6963,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7496,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4754,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5443,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4026,(R Z7737 u99 99),(R u76 Z182 76)⟩,⟨Z1025,Z4869,Z1025,Z1025⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨(R u120 Z2762 120),(R Z6578 u99 99),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z347,Z4276,Z347,Z347⟩,⟨(R (R u24 Z1226 24) u56 56),Z5159,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u103 Z2060 103),(R (R Z5816 u63 63) u127 127),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2993 u124 124),Z6795,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4515,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u60 Z1422 60),Z5318,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),(R Z6100 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R Z7001 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,Z7543,(R u65 Z62 65)⟩,⟨Z931,(R (R Z4783 u63 63) u127 127),Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5471,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6414 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z4134,(R Z7774 u99 99),Z249⟩,⟨(R u93 Z1083 93),Z5064,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5662 u63 63) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6614,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u80 Z388 80),Z4332,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1323,Z5202,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5978,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3051 u127 127),(R Z6838 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4556,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1469 29),Z5341,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R Z7597 u99 99),(R u1 Z99 1)⟩,⟨Z982,Z4803,Z982,Z982⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z6500 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,(R (R Z4187 u63 63) u127 127),(R Z7842 u64 64),Z286⟩,⟨(R Z1145 u88 88),Z5092,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1965,Z5719,Z1965,Z1965⟩,⟨(R u120 Z2878 120),Z6676,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z477,Z4381,Z477,Z477⟩,⟨Z1355,(R (R Z5234 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6018,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3179 u64 64),Z6893,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z715,Z4604,Z715,Z715⟩,⟨(R u93 Z1496 93),Z5373,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2381,Z6210,Z2381,Z2381⟩,⟨Z3545,Z7221,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7347,(R u1 Z9 1)⟩,⟨(R u80 Z817 80),(R (R Z4690 u63 63) u127 127),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1533 93),Z5421,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z6284,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z165 u12 12),Z4002,Z7707,(R Z165 u12 12)⟩,⟨Z1003,Z4844,Z1003,Z1003⟩,⟨Z1825,(R (R Z5576 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2670,Z6550,Z2670,Z2670⟩⟩,⟨⟨Z332,(R (R Z4252 u63 63) u127 127),Z332,Z332⟩,⟨(R u24 Z1202 24),Z5139,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5777,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2952,(R Z6722 u99 99),Z2952,Z2952⟩⟩,⟨⟨Z510,Z4462,Z510,Z510⟩,⟨Z1406,Z5280,Z1406,Z1406⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6068 u99 99),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7513 u99 99),(R u65 Z34 65)⟩,⟨Z906,Z4761,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5452,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z4032,Z7743,Z186⟩,⟨Z1035,Z4883,Z1035,Z1035⟩,⟨Z1860,Z5619,Z1860,Z1860⟩,⟨Z2770,(R Z6586 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u24 Z359 24),Z4294,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1281 93),Z5176,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z5846 u63 63) u127 127),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2997,Z6803,Z2997,Z2997⟩⟩,⟨⟨Z554,Z4528,Z554,Z554⟩,⟨Z1440,(R (R Z5326 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,Z7011,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R Z7556 u64 64),(R u65 Z66 65)⟩,⟨Z936,Z4788,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z4146,(R (R Z7786 u64 64) u99 99),Z262⟩,⟨(R u24 Z1107 24),(R (R Z5072 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1936,Z5678,Z1936,Z1936⟩,⟨(R u120 Z2817 120),(R Z6626 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4342,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1335,Z5208,Z1335,Z1335⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6847 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4567,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),(R Z6168 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,Z7126,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R Z7611 u64 64),(R u1 Z103 1)⟩,⟨Z986,Z4808,Z986,Z986⟩,⟨Z1759,Z5527,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z4198,(R Z7852 u64 64),Z290⟩,⟨(R u24 Z1149 24),(R (R Z5101 u63 63) u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6684,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4388,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1359,(R (R Z5246 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨Z3195,Z6912,Z3195,Z3195⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4618 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,(R (R Z5381 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6218,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3564,Z7242,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7364 u99 99),(R u65 Z21 65)⟩,⟨(R u80 Z827 80),Z4704,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1552,Z5426,Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z6358,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z173,Z4009,Z7721,Z173⟩,⟨(R u24 Z1007 24),Z4854,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1829 44),Z5599,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4258,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1207 24),(R (R Z5147 u63 63) u127 127),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2045,(R (R Z5788 u63 63) u127 127),Z2045,Z2045⟩,⟨Z2965,Z6728,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4469,Z531,Z531⟩,⟨Z1410,Z5301,Z1410,Z1410⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6080,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3339,Z6990,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,Z7519,(R u1 Z38 1)⟩,⟨Z921,Z4769,Z921,Z921⟩,⟨(R u80 Z1638 80),Z5457,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2523 49),Z6394,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4047 u63 63) u127 127),Z7754,(R u1 Z195 1)⟩,⟨Z1039,(R (R Z4893 u63 63) u127 127),Z1039,Z1039⟩,⟨(R Z1867 u99 99),Z5638,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u120 Z2774 120),(R Z6594 u99 99),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z366,(R (R Z4310 u63 63) u127 127),Z366,Z366⟩,⟨(R u93 Z1293 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,(R (R Z5868 u63 63) u127 127),Z2069,Z2069⟩,⟨Z3015,Z6812,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4534,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1445 76),Z5330,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2323 109),Z6130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,Z7024,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7580,(R u65 Z70 65)⟩,⟨Z962,Z4793,Z962,Z962⟩,⟨Z1733,Z5492,Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z4162,Z7806,Z267⟩,⟨Z1127,Z5078,Z1127,Z1127⟩,⟨Z1946,(R (R Z5701 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u103 Z2832 103),Z6658,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4352,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5213,Z1343,Z1343⟩,⟨Z2156,Z5998,Z2156,Z2156⟩,⟨(R u60 Z3067 60),Z6857,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4586 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5357,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,(R Z7137 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z7625,(R u65 Z117 65)⟩,⟨Z991,Z4817,Z991,Z991⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6520,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z4220,Z294,Z294⟩,⟨(R u24 Z1155 24),Z5108,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6692,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z491,Z4404,Z491,Z491⟩,⟨Z1370,Z5258,Z1370,Z1370⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨Z3207,Z6930,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z758 80),Z4651,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1504 29),(R (R Z5389 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R Z6231 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,(R Z7259 u99 99),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7390,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4730 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6366 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4016,(R Z7732 u64 64),(R u76 Z178 76)⟩,⟨Z1018,Z4861,Z1018,Z1018⟩,⟨(R u44 Z1833 44),Z5606,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2734,(R Z6567 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4269,Z343,Z343⟩,⟨(R u24 Z1215 24),Z5152,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5801 u63 63) u127 127),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2989,(R Z6739 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z541 76),Z4496,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1415,Z5313,Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z6090,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,Z6995,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7533 u99 99),(R u1 Z42 1)⟩,⟨Z925,Z4774,Z925,Z925⟩,⟨(R u80 Z1651 80),(R (R Z5463 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2528 49),Z6406,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4126,(R Z7770 u99 99),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z5057,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2778,Z6606,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z381 80),Z4318,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1310,Z5195,Z1310,Z1310⟩,⟨Z2074,Z5962,Z2074,Z2074⟩,⟨(R (R Z3047 u124 124) u127 127),Z6829,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4551 u63 63) u127 127),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1453 76),Z5335,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2328 109),Z6138,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,Z7042,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,Z7586,(R u1 Z89 1)⟩,⟨Z970,Z4799,Z970,Z970⟩,⟨Z1737,(R (R Z5498 u63 63) u127 127),Z1737,Z1737⟩,⟨Z2575,(R Z6448 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z281,Z4172,(R Z7811 u64 64),Z281⟩,⟨Z1140,Z5086,Z1140,Z1140⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨(R u120 Z2871 120),Z6666,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4366 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,Z5224,Z1349,Z1349⟩,⟨Z2180,Z6010,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6862 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4598,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),Z5366,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6196,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,Z7165,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3984,Z7694,(R Z139 u99 99)⟩,⟨(R u24 Z995 24),(R (R Z4825 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1791 u39 39),Z5545,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6530 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z4230,Z298,Z298⟩,⟨Z1190,Z5117,Z1190,Z1190⟩,⟨(R u103 Z2013 103),(R (R Z5746 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2927 113),(R Z6700 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4420 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1385,Z5263,Z1385,Z1385⟩,⟨(R Z2238 u108 108),Z6048,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u120 Z3305 120),Z6954,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z806 80),Z4666,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1509 29),(R (R Z5402 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2470 80),Z6250,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3615,(R Z7291 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7326,(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4676,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),Z6272,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z162 u12 12),Z3992,(R Z7702 u99 99),(R Z162 u12 12)⟩,⟨(R u24 Z1000 24),Z4839,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R u120 Z2661 120),Z6540,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4248,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),Z5133,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5768,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2942,Z6718,Z2942,Z2942⟩⟩,⟨⟨Z503,Z4442,Z503,Z503⟩,⟨Z1401,(R (R Z5276 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u44 Z2244 44),Z6062,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3319,Z6966,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7497,(R u65 Z30 65)⟩,⟨Z883,Z4757,Z883,Z883⟩,⟨(R u93 Z1582 93),Z5447,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z183,Z4027,(R Z7738 u99 99),Z183⟩,⟨Z1029,Z4870,Z1029,Z1029⟩,⟨(R u44 Z1838 44),Z5615,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2763 120),(R Z6580 u99 99),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z353,Z4278,Z353,Z353⟩,⟨(R (R u24 Z1227 24) u56 56),Z5160,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u103 Z2061 103),Z5841,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2994 u124 124),Z6798,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4519,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1424,Z5320,Z1424,Z1424⟩,⟨(R u109 Z2316 109),Z6102,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R Z7003 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7544,(R u65 Z63 65)⟩,⟨Z932,Z4784,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5472 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6416 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z250,Z4136,(R (R Z7775 u64 64) u99 99),Z250⟩,⟨(R u93 Z1088 93),Z5067,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5671 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z6616,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u80 Z390 80),Z4333,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1327,Z5203,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5980,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),(R Z6839 u99 99),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4562,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1473 29),Z5342,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6156,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7118,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R Z7599 u99 99),(R u1 Z100 1)⟩,⟨Z983,Z4804,Z983,Z983⟩,⟨Z1754,(R (R Z5520 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2586 49),Z6502,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z287,(R (R Z4188 u63 63) u127 127),Z7844,Z287⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨(R u120 Z2880 120),Z6678,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z478,Z4384,Z478,Z478⟩,⟨Z1356,Z5238,Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6020,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3181 u64 64),(R Z6900 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z722,Z4613,Z722,Z722⟩,⟨(R u93 Z1497 93),Z5375,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨Z3546,Z7224,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7350,(R u1 Z18 1)⟩,⟨(R u80 (R u76 Z820 76) 80),(R (R Z4691 u63 63) u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1534 93),Z5422,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),(R Z6292 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z166 u12 12),Z4003,Z7709,(R Z166 u12 12)⟩,⟨Z1004,(R (R Z4848 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u44 Z1826 44),(R (R Z5580 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2673 120),Z6552,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4254,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1203 24),Z5142,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2030,(R (R Z5778 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u60 Z2958 60),Z6723,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z512,(R (R Z4466 u63 63) u127 127),Z512,Z512⟩,⟨Z1407,(R (R Z5284 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6070,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3327,Z6986,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7514,Z35⟩,⟨Z907,Z4763,Z907,Z907⟩,⟨(R Z1604 u127 127),(R (R Z5453 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2519 113),Z6388,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4042,Z7744,(R u76 Z187 76)⟩,⟨(R Z1036 u88 88),Z4884,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1863,Z5632,Z1863,Z1863⟩,⟨(R u120 Z2771 120),(R Z6588 u99 99),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z360,Z4296,Z360,Z360⟩,⟨(R u93 Z1286 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5852 u63 63) u127 127),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R Z2998 u124 124),(R Z6805 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z557,Z4529,Z557,Z557⟩,⟨Z1441,Z5327,Z1441,Z1441⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,Z7013,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,Z7559,(R u65 Z67 65)⟩,⟨Z941,Z4789,Z941,Z941⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6428,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z4150,(R Z7789 u99 99),Z263⟩,⟨(R u24 Z1108 24),Z5073,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1937,(R (R Z5679 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6628 u64 64),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4346,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1337,Z5209,Z1337,Z1337⟩,⟨(R u44 Z2150 44),Z5992,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z3061 60),(R Z6848 u99 99),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4568,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5351 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6178,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,(R Z7127 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,Z7619,(R u1 Z104 1)⟩,⟨Z988,(R (R Z4812 u63 63) u127 127),Z988,Z988⟩,⟨Z1760,(R (R Z5531 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6514,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z4202,Z291,Z291⟩,⟨(R u24 Z1151 24),Z5103,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1972,Z5733,Z1972,Z1972⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6686 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4396,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨(R u44 Z2197 44),(R Z6028 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3196,Z6921,Z3196,Z3196⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4619 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5383,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6220,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3566,Z7245,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7375,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4706 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R (R Z5430 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6360,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z174,Z4010,(R Z7722 u64 64),Z174⟩,⟨(R u24 Z1008 24),Z4857,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1830,Z5601,Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z6562,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4260,Z340,Z340⟩,⟨(R u24 Z1209 24),Z5148,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2048,Z5796,Z2048,Z2048⟩,⟨Z2978,Z6729,Z2978,Z2978⟩⟩,⟨⟨(R Z534 u12 12),Z4470,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1411,(R (R Z5302 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6082,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3341,(R Z6991 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R Z7521 u64 64),(R u1 Z39 1)⟩,⟨Z922,Z4770,Z922,Z922⟩,⟨(R u80 Z1642 80),Z5458,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2524 49),Z6396,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4048 u63 63) u127 127),Z7757,(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),Z4896,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5642 u63 63) u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 Z2775 120),(R Z6596 u99 99),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4312 u63 63) u127 127),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1299 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2070 120),Z5954,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3041,Z6813,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z593 76),Z4536,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1447 76),Z5331,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,Z7025,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,Z7582,(R u65 Z71 65)⟩,⟨Z967,Z4794,Z967,Z967⟩,⟨Z1734,(R (R Z5493 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6438,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z4164,(R Z7807 u64 64),Z270⟩,⟨Z1128,Z5079,Z1128,Z1128⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R u120 Z2867 120),Z6660,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5215,Z1344,Z1344⟩,⟨Z2170,Z6000,Z2170,Z2170⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6858,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z671,(R (R Z4587 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1489 93),Z5358,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6190,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3496,(R Z7139 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,(R Z7688 u99 99),(R u65 Z125 65)⟩,⟨Z992,Z4819,Z992,Z992⟩,⟨(R Z1787 u39 39),(R (R Z5541 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z6524,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z295,Z4226,Z295,Z295⟩,⟨(R u24 Z1158 24),Z5109,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1976,Z5741,Z1976,Z1976⟩,⟨Z2893,Z6694,Z2893,Z2893⟩⟩,⟨⟨Z495,Z4414,Z495,Z495⟩,⟨Z1380,Z5259,Z1380,Z1380⟩,⟨Z2231,Z6036,Z2231,Z2231⟩,⟨Z3208,Z6946,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z759 80),Z4652,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1506 29),Z5397,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6232 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3591,Z7269,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7490,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4731 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6368 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z179,Z4022,(R Z7733 u99 99),Z179⟩,⟨Z1019,Z4862,Z1019,Z1019⟩,⟨Z1834,(R (R Z5607 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2742,(R Z6568 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z344 103),Z4272,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1218 24),Z5155,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2057 103),Z5805,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2990,Z6740,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4510 u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u60 Z1417 60),Z5314,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3357,Z6998,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,Z7540,(R u1 Z43 1)⟩,⟨Z926,Z4775,Z926,Z926⟩,⟨(R Z1654 u88 88),Z5464,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z6408,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4128,(R Z7771 u99 99),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5058,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5656,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,Z6608,Z2779,Z2779⟩⟩,⟨⟨Z383,Z4322,Z383,Z383⟩,⟨Z1311,Z5196,Z1311,Z1311⟩,⟨(R u120 Z2075 120),Z5966,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6831,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4552 u63 63) u127 127),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1456 76),Z5338,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨Z3455,(R Z7059 u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R Z7587 u64 64),(R u1 Z90 1)⟩,⟨Z971,Z4800,Z971,Z971⟩,⟨Z1749,(R (R Z5502 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6494,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z4182,(R Z7817 u64 64),Z282⟩,⟨(R Z1142 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u120 Z2872 120),Z6668,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z455,(R (R Z4367 u63 63) u127 127),Z455,Z455⟩,⟨Z1351,Z5225,Z1351,Z1351⟩,⟨Z2182,Z6012,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),Z4599,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1493 93),Z5368,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6198 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3503,(R Z7171 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3986,Z7695,Z141⟩,⟨(R u24 Z996 24),Z4831,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,(R (R Z5550 u63 63) u127 127),Z1818,Z1818⟩,⟨(R Z2626 u99 99),(R Z6532 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z299,Z4231,Z299,Z299⟩,⟨Z1191,Z5121,Z1191,Z1191⟩,⟨(R u103 Z2019 103),(R (R Z5752 u63 63) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),Z6704,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4422,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R (R Z2239 u99 99) u108 108),Z6050,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u120 Z3310 120),Z6956,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4668,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1510 29),Z5403,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2471 80),Z6252,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3618,Z7309,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7344 u99 99),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4686,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1531 93),Z5419,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6274,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3994,(R Z7703 u99 99),(R Z163 u12 12)⟩,⟨(R u24 Z1001 24),Z4842,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1823 44),(R (R Z5571 u63 63) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2666 120),Z6546,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z329,(R (R Z4250 u63 63) u127 127),Z329,Z329⟩,⟨(R Z1198 u88 88),Z5136,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2027 103),Z5772,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2946,Z6720,Z2946,Z2946⟩⟩,⟨⟨Z504,Z4450,Z504,Z504⟩,⟨Z1403,Z5278,Z1403,Z1403⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6064,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3320,Z6982,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7498,(R u65 Z31 65)⟩,⟨Z894,Z4758,Z894,Z894⟩,⟨(R u93 Z1590 93),Z5448,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4028,(R (R Z7740 u64 64) u99 99),(R u76 Z184 76)⟩,⟨Z1030,Z4871,Z1030,Z1030⟩,⟨Z1856,(R (R Z5616 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u120 Z2764 120),(R Z6582 u99 99),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z354,Z4280,Z354,Z354⟩,⟨Z1254,Z5163,Z1254,Z1254⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5842 u63 63) u127 127),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R Z2995 u124 124),Z6800,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4526,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u60 Z1426 60),Z5322,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z6106,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R Z7007 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R Z7545 u64 64),(R u65 Z64 65)⟩,⟨Z933,Z4785,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z4138,(R Z7784 u99 99),Z255⟩,⟨Z1091,Z5068,Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5673,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z6620,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z392,Z4334,Z392,Z392⟩,⟨Z1329,Z5206,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z5986,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6840,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4564,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1476 29),Z5345,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z6160,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,Z7120,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,Z7606,(R u1 Z101 1)⟩,⟨Z984,Z4806,Z984,Z984⟩,⟨Z1755,Z5522,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z6504,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z288,Z4190,Z7846,Z288⟩,⟨(R Z1147 u88 88),Z5096,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5723,Z1968,Z1968⟩,⟨(R u120 Z2883 120),Z6680,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4385,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1357,Z5242,Z1357,Z1357⟩,⟨Z2187,Z6022,Z2187,Z2187⟩,⟨(R Z3182 u64 64),Z6906,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z724,Z4614,Z724,Z724⟩,⟨(R u93 Z1498 93),Z5376,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3547,(R Z7239 u99 99),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7351,(R u65 Z19 65)⟩,⟨(R u80 (R u76 Z821 76) 80),(R (R Z4692 u63 63) u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1535 93),Z5424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z6350,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z167 u12 12),Z4006,Z7710,(R Z167 u12 12)⟩,⟨Z1005,Z4850,Z1005,Z1005⟩,⟨(R u44 Z1827 44),(R (R Z5586 u63 63) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2678 u124 124),Z6554,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z334,Z4255,Z334,Z334⟩,⟨(R u24 Z1204 24),Z5143,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R u60 Z2959 60),Z6725,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z524,(R (R Z4467 u63 63) u127 127),Z524,Z524⟩,⟨Z1408,Z5292,Z1408,Z1408⟩,⟨(R u44 Z2253 44),Z6072,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3328,Z6987,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7516,(R u1 Z36 1)⟩,⟨Z908,(R (R Z4767 u63 63) u127 127),Z908,Z908⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6390,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,Z4044,Z7745,Z190⟩,⟨(R Z1037 u88 88),Z4887,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5633,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u120 Z2772 120),(R Z6590 u99 99),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u24 Z363 24),Z4306,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1287 93),Z5178,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,(R (R Z5856 u63 63) u127 127),Z2067,Z2067⟩,⟨Z2999,Z6807,Z2999,Z2999⟩⟩,⟨⟨Z558,Z4530,Z558,Z558⟩,⟨(R u76 Z1442 76),Z5328,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z6126,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,Z7014,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R Z7565 u64 64),(R u65 Z68 65)⟩,⟨Z959,Z4790,Z959,Z959⟩,⟨Z1723,(R (R Z5480 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6430,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z264,Z4152,(R (R Z7796 u64 64) u99 99),Z264⟩,⟨(R u24 Z1111 24),Z5076,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,(R (R Z5692 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u120 Z2820 120),Z6654,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z406,Z4347,Z406,Z406⟩,⟨Z1341,Z5211,Z1341,Z1341⟩,⟨(R u44 Z2151 44),(R Z5994 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6850 u99 99),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4582,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5353,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6180,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3491,(R Z7128 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,Z7620,(R u65 Z115 65)⟩,⟨Z989,Z4815,Z989,Z989⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z4206,Z292,Z292⟩,⟨(R u24 Z1152 24),Z5105,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6688 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4399,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1368,Z5253,Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z6030,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3198,Z6924,Z3198,Z3198⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4620 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5384,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3575,Z7246,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7385,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4707 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6362,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4012,Z7725,(R u76 Z175 76)⟩,⟨Z1009,(R (R Z4858 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4262,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1212 24),Z5150,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5797,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2979,(R Z6730 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z536 u12 12),Z4486,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1413,(R (R Z5306 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6084,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3351,(R Z6992 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7523,(R u1 Z40 1)⟩,⟨Z923,Z4771,Z923,Z923⟩,⟨(R u80 Z1644 80),Z5459,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2525 49),(R Z6398 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,Z7761,(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),(R (R Z4897 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5645,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u120 Z2776 120),(R (R Z6598 u64 64) u99 99),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4314,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1304,(R (R Z5192 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u120 Z2072 120),Z5956,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3045,Z6815,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z594 76),Z4546,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1450,Z5333,Z1450,Z1450⟩,⟨(R u109 Z2325 109),(R Z6134 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,Z7029,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7583,Z87⟩,⟨Z968,Z4797,Z968,Z968⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4166,Z7808,Z276⟩,⟨Z1138,Z5081,Z1138,Z1138⟩,⟨Z1949,Z5710,Z1949,Z1949⟩,⟨(R u120 Z2868 120),Z6662,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5216,Z1347,Z1347⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6860,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4588 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),Z5361,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6192,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,Z7146,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,Z7689,(R u65 Z126 65)⟩,⟨Z993,Z4820,Z993,Z993⟩,⟨(R Z1788 u39 39),Z5542,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z6526,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z4227,Z296,Z296⟩,⟨Z1186,Z5110,Z1186,Z1186⟩,⟨(R u103 Z2007 103),(R (R Z5742 u63 63) u127 127),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4418 u63 63) u127 127),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1383,Z5261,Z1383,Z1383⟩,⟨(R (R Z2236 u99 99) u108 108),Z6038,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3209,Z6948,Z3209,Z3209⟩⟩,⟨⟨Z776,Z4654,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5398,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6238,Z2435,Z2435⟩,⟨Z3613,Z7280,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,Z7493,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4732 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6370,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z4023,(R Z7735 u99 99),Z180⟩,⟨Z1023,Z4866,Z1023,Z1023⟩,⟨(R u44 Z1835 44),Z5608,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2754,(R Z6570 u99 99),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),Z4273,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z5156 u63 63) u127 127),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u103 Z2058 103),(R (R Z5806 u63 63) u127 127),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2991,(R Z6747 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4511 u63 63) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1418,Z5316,Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z6094,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,Z6999,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,Z7541,(R u1 Z44 1)⟩,⟨Z927,Z4777,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5466,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z4130,(R Z7772 u99 99),Z244⟩,⟨(R u93 Z1077 93),Z5060,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6610,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z384 80),Z4326,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1321,Z5198,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3049 u124 124),Z6833,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4553,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1461 u124 124),(R (R Z5339 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,Z7066,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7588 u99 99),(R u1 Z91 1)⟩,⟨Z979,Z4801,Z979,Z979⟩,⟨Z1750,(R (R Z5508 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6496,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z4184,Z7835,Z283⟩,⟨(R Z1143 u88 88),Z5088,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,(R (R Z5716 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u120 Z2874 120),(R Z6672 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z459,(R (R Z4368 u63 63) u127 127),Z459,Z459⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨(R Z2183 u108 108),Z6014,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6876,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z710 80),Z4600,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),Z5371,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z6200 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z147,Z3988,(R Z7696 u64 64),Z147⟩,⟨Z997,Z4833,Z997,Z997⟩,⟨Z1819,Z5552,Z1819,Z1819⟩,⟨Z2628,(R Z6534 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨Z1193,(R (R Z5126 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z5754,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2933 113),(R Z6708 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4426,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1394,(R (R Z5267 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R Z2240 u99 99) u108 108),Z6052,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6957,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4671 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),Z6254,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3619,Z7312,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7345,(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4687,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1532 93),Z5420,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z6278,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z164,Z3998,Z7706,Z164⟩,⟨(R u24 Z1002 24),Z4843,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u120 Z2667 120),Z6548,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4251 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1199 u88 88),Z5138,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5773 u63 63) u127 127),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u60 Z2947 60),Z6721,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨Z1404,Z5279,Z1404,Z1404⟩,⟨(R u44 Z2247 44),(R Z6066 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3323,(R Z6983 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7500 u64 64),(R u65 Z32 65)⟩,⟨Z904,Z4759,Z904,Z904⟩,⟨(R u93 Z1591 93),Z5449,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4030,Z7742,(R u76 Z185 76)⟩,⟨Z1031,(R (R Z4875 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1857,Z5618,Z1857,Z1857⟩,⟨Z2768,(R Z6584 u99 99),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z356 24),Z4288,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1255 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2063 103),Z5845,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2996 u124 124),Z6801,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4527,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u60 Z1431 60),Z5325,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),Z6114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z7010,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,Z7554,(R u65 Z65 65)⟩,⟨Z934,Z4787,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5475,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6420,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z4142,(R Z7785 u99 99),Z261⟩,⟨Z1095,Z5071,Z1095,Z1095⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6624,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4336,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1330,(R (R Z5207 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z5988,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3056 60),Z6842,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4566,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5347,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),(R Z6166 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,Z7125,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,Z7607,(R u1 Z102 1)⟩,⟨Z985,Z4807,Z985,Z985⟩,⟨Z1756,Z5523,Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z6510,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z4194,(R Z7848 u64 64),Z289⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨Z1969,(R (R Z5724 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u120 Z2887 120),Z6682,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4386,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6024,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3183,Z6909,Z3183,Z3183⟩⟩,⟨⟨(R Z745 u16 16),Z4616,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5380,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6216,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3550,Z7240,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7354,(R u65 Z20 65)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4702,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1536 93),Z5425,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z172 76),Z4007,Z7720,(R u76 Z172 76)⟩,⟨(R u24 Z1006 24),Z4852,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6558,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4256,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1206 24),Z5146,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2043,(R (R Z5782 u63 63) u127 127),Z2043,Z2043⟩,⟨(R u60 Z2962 60),Z6726,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z525,(R (R Z4468 u63 63) u127 127),Z525,Z525⟩,⟨Z1409,(R (R Z5297 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6078,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3337,Z6989,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7517,(R u1 Z37 1)⟩,⟨Z920,Z4768,Z920,Z920⟩,⟨(R (R Z1629 u16 16) u64 64),Z5455,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,Z6392,Z2522,Z2522⟩⟩,⟨⟨Z194,(R (R Z4046 u63 63) u127 127),(R Z7747 u64 64),Z194⟩,⟨(R Z1038 u88 88),(R (R Z4888 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5637 u63 63) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u120 Z2773 120),(R Z6592 u99 99),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z365 24),Z4308,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1292 93),Z5181,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2068 120),(R (R Z5862 u63 63) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3009 60),Z6810,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z564,Z4532,Z564,Z564⟩,⟨Z1444,Z5329,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z6128,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R Z7015 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R Z7579 u99 99),(R u65 Z69 65)⟩,⟨Z960,Z4792,Z960,Z960⟩,⟨Z1725,Z5489,Z1725,Z1725⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z265,Z4156,Z7805,Z265⟩,⟨Z1114,Z5077,Z1114,Z1114⟩,⟨Z1943,(R (R Z5697 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6656,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z5212,Z1342,Z1342⟩,⟨(R u44 Z2152 44),(R Z5996 u99 99),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z6855 u64 64) u99 99),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4584,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5356,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7622 u64 64),(R u65 Z116 65)⟩,⟨(R u24 Z990 24),Z4816,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6518,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z4210,Z293,Z293⟩,⟨(R u24 Z1154 24),Z5106,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1974,(R (R Z5737 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6690,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4402,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1369,(R (R Z5257 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z6032,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3206,Z6927,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z755 80),Z4650,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z5388,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6226,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3578,Z7249,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7386,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4708 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5433,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6364,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4014,(R Z7731 u64 64),(R u76 Z176 76)⟩,⟨Z1017,Z4859,Z1017,Z1017⟩,⟨(R u44 Z1832 44),Z5603,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2731,(R Z6566 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),Z4266,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1213 24),Z5151,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5800,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2982,Z6737,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z539 76),Z4494,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1414,(R (R Z5312 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7531 u99 99),(R u1 Z41 1)⟩,⟨Z924,Z4773,Z924,Z924⟩,⟨(R u80 Z1648 80),Z5462,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2526 49),(R Z6400 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4124,(R Z7767 u64 64),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R (R Z4903 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),(R (R Z5646 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2777,(R (R Z6600 u64 64) u99 99),Z2777,Z2777⟩⟩,⟨⟨Z380,Z4316,Z380,Z380⟩,⟨Z1307,Z5193,Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z5958,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4550 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1451 76),Z5334,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2326 109),(R Z6136 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7030 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z7585,Z88⟩,⟨Z969,(R (R Z4798 u63 63) u127 127),Z969,Z969⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨Z2574,Z6442,Z2574,Z2574⟩⟩,⟨⟨Z277,Z4170,Z7810,Z277⟩,⟨Z1139,Z5083,Z1139,Z1139⟩,⟨Z1954,Z5711,Z1954,Z1954⟩,⟨(R u120 Z2869 120),Z6664,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4365 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R (R Z5221 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6861,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),Z4596,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6194,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,(R Z7151 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,Z7692,(R u65 Z128 65)⟩,⟨(R u24 Z994 24),Z4821,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6528,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z297,Z4228,Z297,Z297⟩,⟨Z1187,(R (R Z5114 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u103 Z2012 103),Z5745,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2921 113),(R Z6698 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4419 u63 63) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨(R (R Z2237 u99 99) u108 108),Z6046,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u120 Z3304 120),Z6951,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4656,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1508 29),Z5401,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6242,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3614,Z7285,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,Z7495,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4751,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6372,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4024,(R Z7736 u99 99),(R u76 Z181 76)⟩,⟨Z1024,(R (R Z4867 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u44 Z1836 44),Z5610,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2757 u56 56),(R Z6572 u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4274,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5158,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5810 u63 63) u127 127),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2992,Z6793,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4512 u63 63) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u60 Z1420 60),Z5317,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R Z6098 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z7000 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7542,(R u1 Z45 1)⟩,⟨Z928,Z4779,Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5467,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6412,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z4132,(R Z7773 u99 99),Z247⟩,⟨(R u93 Z1082 93),Z5062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6612,Z2785,Z2785⟩⟩,⟨⟨Z386,Z4330,Z386,Z386⟩,⟨Z1322,Z5199,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5976,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6834,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4554,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1468 29),Z5340,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z7082,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,Z7589,(R u1 Z92 1)⟩,⟨Z980,Z4802,Z980,Z980⟩,⟨Z1751,Z5515,Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R Z6498 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,(R (R Z4186 u63 63) u127 127),(R Z7841 u64 64),Z285⟩,⟨(R Z1144 u88 88),Z5091,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,Z5718,Z1963,Z1963⟩,⟨(R u120 Z2877 120),Z6674,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z466,Z4370,Z466,Z466⟩,⟨Z1354,Z5230,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6016,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3158,(R Z6883 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z711 80),Z4602,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6204,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3506,Z7207,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z154,Z3990,(R Z7697 u99 99),Z154⟩,⟨Z998,Z4836,Z998,Z998⟩,⟨(R u44 Z1820 44),Z5553,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2651 u56 56),(R Z6536 u99 99),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨(R Z1195 u88 88),Z5127,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5759,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2934 113),(R Z6712 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4430,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨(R Z2241 u99 99),Z6058,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3317,(R Z6958 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4672 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1528 93),Z5410,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2477 80),(R Z6260 u99 99),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3620,Z7315,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37341 ok37341)
