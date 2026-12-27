import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s27262 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1080971123556745246) (lf 286725) (lf 286725)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 1144030862041055310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576181) (lf 8560117990604973473806) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7453250302387237781643) (lf 1008923975214694486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564843) (lf 9372080983420424912926) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130504671606538262) (lf 6241820749) (lf 6241820749)) (node (lf 8389533793) (lf 135249997512726) (lf 8389533793) (lf 8389533793))) (node (node (lf 711652314142883974) (lf 8264925054926368129048) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1026932878448541828) (lf 1135002771931119662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 1130522267685158992) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 7969822193439333613606) (lf 3211591) (lf 3211591))) (node (node (lf 3020201989) (lf 105564659515436) (lf 3020201989) (lf 3020201989)) (node (lf 61028197523471) (lf 9371864829330008408128) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 7969876220142187741192) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 810737553325326360) (lf 8781541992974418231352) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 1089541) (lf 1144008874291871788) (lf 1089541) (lf 1089541)) (node (lf 134702591025301) (lf 7527055295275178770462) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 9372026969911710318676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 6125057704176870785044) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671480967) (lf 1144052854756982908) (lf 10671480967) (lf 10671480967)) (node (lf 8389107757) (lf 1008900880974020652) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1130533259983028262) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 8707800033984021921814) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846089) (lf 8265006119719660945432) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933703852103) (lf 864790089736650804) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 6789068426640514777096) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 9003074048749571244070) (lf 3359063) (lf 3359063))) (node (node (lf 3825524773) (lf 131953073193006) (lf 3825524773) (lf 3825524773)) (node (lf 12396716465226540220488) (lf 8855446067257749012544) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203907735727) (lf 8707836055084459556872) (lf 140203907735727) (lf 140203907735727)) (node (lf 11544059948) (lf 8560226106682844512324) (lf 11544059948) (lf 11544059948)))) (node (node (node (lf 13221601413) (lf 1135012670153392192) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544570687510) (lf 7822284265248361283614) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 15101272279) (lf 1130517864806744072) (lf 15101272279) (lf 15101272279)) (node (lf 135256306680024) (lf 7674674278363839266836) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1543675923) (lf 6346391613663047041048) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 9298122878036193493036) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 15973179502) (lf 15101305049) (lf 15101305049)) (node (lf 3457327) (lf 130852890460196) (lf 3457327) (lf 3457327))) (node (node (lf 101715094446217) (lf 963853888912998424) (lf 101715094446217) (lf 101715094446217)) (node (lf 99135164195684672269221896) (lf 8265060178308352278580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145191) (lf 6789140484234552836104) (lf 16175145191) (lf 16175145191)) (node (lf 3473761) (lf 114362497499206) (lf 3473761) (lf 3473761))) (node (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610181) (lf 139646433083464) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 107761535320076) (lf 7584194665) (lf 7584194665)) (node (lf 639043) (lf 8707836089169320017990) (lf 639043) (lf 639043)))) (node (node (node (lf 13355786375) (lf 139651063988296) (lf 13355786375) (lf 13355786375)) (node (lf 12953526425) (lf 9298077834343338311710) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 891797947900542990) (lf 2056413) (lf 2056413)) (node (lf 1139548160517701820) (lf 90170020102166) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 810731505810817156) (lf 774702703623634968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 680003) (lf 864786791201767470) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130522266879852612) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 9002902910864219226148) (lf 3440955) (lf 3440955))) (node (node (lf 86441664369572064459407374) (lf 9372080980121890029592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 121510062301381) (lf 9298239976024551850036) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 114358336749576) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211639) (lf 130857453863016) (lf 3211639) (lf 3211639))) (node (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 954875276826361932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 7305586271203111387150) (lf 16443662547) (lf 16443662547)) (lf 16912449603)))) (node (node (node (node (lf 1204357) (lf 783720904101576748) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 131956428636256) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 1144031961552699470) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 8560172033800502018062) (lf 16443547861) (lf 16443547861))) (node (node (lf 13758472331) (lf 1135024766928781398) (lf 13758472331) (lf 13758472331)) (node (lf 1466523) (lf 9297969755648862617644) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 11007123492) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7969822184643240591382) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664902) (lf 7084360455804573614104) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 1130538760359821392) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 7305793449980110340134) (lf 3457353) (lf 3457353))) (node (node (lf 810742502000967812) (lf 116559775957036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100949364644899552838074382) (lf 1080969471202017344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 9076680864566774104072) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 107212584845336) (lf 8707800052675719594040) (lf 107212584845336) (lf 107212584845336)))) (node (node (node (lf 4630585349) (lf 1008905283517022260) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 8855220868584682405918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 9372081014206750490710) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323415) (lf 7305649324896429572116) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96217938911367) (lf 95667712540696) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058221) (lf 8265060173910305767468) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 13154607172) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 7969741127546529169444) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560971784) (lf 918817891968155672) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 48933166964745) (lf 8855301945472603127860) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863)) (node (lf 3539287) (lf 118759604551736) (lf 3539287) (lf 3539287))) (node (node (lf 7046897703) (lf 12080185396) (lf 7046897703) (lf 7046897703)) (node (lf 16175079633) (lf 9372026958916594040896) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 9003056017858387312648) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 12080144436) (lf 8560262135479863541828) (lf 12080144436) (lf 12080144436)))) (node (node (node (lf 1105927) (lf 112155286896707) (lf 1105927) (lf 1105927)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 14564368537) (lf 1130537656016338952) (lf 14564368537) (lf 14564368537)) (node (lf 134155989614776) (lf 7969876226739257507860) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14161207443) (lf 711652308840333336) (lf 14161207443) (lf 14161207443)) (node (lf 17114341567) (lf 9372080991117006307372) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 16510050422) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 7305739405685070168100) (lf 3391797) (lf 3391797))) (node (node (lf 14564139161) (lf 1143997876692172824) (lf 14564139161) (lf 14564139161)) (node (lf 1053954476615417994) (lf 963869282075787316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 9002749773083725561864) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 130855172161606) (lf 3195235) (lf 3195235))) (node (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (node (lf 102762089264516544363790356) (lf 1135023662652096584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 127552744914956) (lf 132507192107241) (lf 132507192107241)) (node (lf 14228676692) (lf 9003056051943247773766) (lf 14228676692) (lf 14228676692)))) (node (node (node (lf 11208417415) (lf 1080976068271767619) (lf 11208417415) (lf 11208417415)) (node (lf 516139) (lf 1134993975838097438) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130533258372415502) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 91269531746326) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 954862087049461892) (lf 7895981166252251250712) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1728707) (lf 8855301942174068244526) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 9076770951952484466724) (lf 3375425) (lf 3375425))) (node (node (lf 1581215) (lf 105563719991326) (lf 1581215) (lf 1581215)) (node (lf 130305886822541) (lf 105558351347776) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 130851011411976) (lf 139104127639725) (lf 139104127639725)) (node (lf 3219847) (lf 134156257230956) (lf 3219847) (lf 3219847))) (node (node (lf 11142328850567594852390) (lf 139651667968076) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9003002017000365523092) (lf 8265096220299510841420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157)) (lf 17046683715)))) (node (node (node (node (lf 1204359) (lf 94568939323436) (lf 1204359) (lf 1204359)) (node (lf 93089501971846011145191444) (lf 139654083887216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 1144046255204073550) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 8560226076996030562318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112711552835717) (lf 1080987068958376032) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056347) (lf 7822284272944942678060) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 11140382747) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301653) (lf 8855247886883911794712) (lf 31337759301653) (lf 31337759301653)) (node (lf 117661100425350) (lf 8855401021365870575662) (lf 117661100425350) (lf 117661100425350)) (node (lf 9003074085041038983332) (lf 76974940848136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359055) (lf 8707745999584586399782) (lf 3359055) (lf 3359055))) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62127843434573) (lf 8265096213702441074752) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 8707754990291166740488) (lf 69826572574799) (lf 69826572574799)) (node (lf 954870333587488792) (lf 9002983986652628320312) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 4630683653) (lf 107215269199936) (lf 4630683653) (lf 4630683653)) (node (lf 3825623079) (lf 810734799177547806) (lf 3825623079) (lf 3825623079)) (node (lf 53332287332425) (lf 9372081028500401651824) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896633) (lf 7674593213570546450452) (lf 16577896633) (lf 16577896633))) (node (node (lf 1171593) (lf 112160387203096) (lf 1171593) (lf 1171593)) (node (lf 532543) (lf 1080958476085739564) (lf 532543) (lf 532543)) (node (lf 14967038111) (lf 13959913552) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 9076545771971115532324) (lf 3408159) (lf 3408159))) (node (node (lf 12416393367) (lf 1134990677303164952) (lf 12416393367) (lf 12416393367)) (node (lf 44535120437257) (lf 98961281581108) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7231799291609604079624) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 135252279214136) (lf 3391835) (lf 3391835))) (node (node (lf 7046733833) (lf 117659824472116) (lf 7046733833) (lf 7046733833)) (node (lf 14430150867) (lf 1008918473160097864) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 81373255860236) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 13087801408) (lf 9003056050843736145988) (lf 13087801408) (lf 13087801408)))) (node (node (node (lf 4764803079) (lf 116561319460936) (lf 4764803079) (lf 4764803079)) (node (lf 4362543129) (lf 954849988058873886) (lf 4362543129) (lf 4362543129)) (node (lf 778323) (lf 16845471756) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 7969885233938512265236) (lf 2089211) (lf 2089211))) (node (node (lf 29138736029701) (lf 7895918115857467949080) (lf 29138736029701) (lf 29138736029701)) (node (lf 1581121) (lf 810743595673223214) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1130517868027969592) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 9002839860469435924516) (lf 3359031) (lf 3359031))) (node (node (lf 1302683) (lf 8265105198911463276568) (lf 1302683) (lf 1302683)) (node (lf 59928820162573) (lf 1144013269854961716) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 7674593206973476683784) (lf 16040943819) (lf 16040943819)) (node (lf 3178857) (lf 129756331606096) (lf 3178857) (lf 3178857))) (node (node (lf 130303739125901) (lf 14227767368) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 1135024762163740744) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919587536) (lf 7674674273965792755724) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 15033172003) (lf 8781623070961850581072) (lf 15033172003) (lf 15033172003)))) (node (node (node (lf 4899151881) (lf 1144026468625399884) (lf 4899151881) (lf 4899151881)) (node (lf 417819) (lf 9298113863140357341214) (lf 417819) (lf 417819)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 1148555359906676926) (lf 7674593214670058078230) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 47830836387863) (lf 9371720692151699734552) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926090784102505085681668) (lf 1144009971320029230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 972886381565771846) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 108862791794726) (lf 3506497) (lf 3506497))) (node (node (lf 1843393) (lf 116558836432926) (lf 1843393) (lf 1843393)) (node (lf 8707854109071898132620) (lf 1080969471201968192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 7674674271766769500168) (lf 132507057823917) (lf 132507057823917)) (node (lf 3441023) (lf 7969876246530466807864) (lf 3441023) (lf 3441023))) (node (node (lf 131403384938639) (lf 16107044942) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 8855401037858544992332) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 9076536752677232869390) (lf 68727329169461) (lf 68727329169461)) (lf 878307491057238046)))) (node (node (node (node (lf 1597579) (lf 1008900885470511148) (lf 1597579) (lf 1597579)) (node (lf 103916265447589) (lf 9297933719155262193694) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 9371909876321398472788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 6789077440436839301140) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961593097067773902854) (lf 1135039060579942512) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130512369261789222) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 7527136356769936703512) (lf 48932092846103) (lf 48932092846103)) (node (lf 44535120453701) (lf 9372026949020989390894) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7231763262812585050120) (lf 7047274535) (lf 7047274535)) (node (lf 3244369) (lf 8560226090190170095654) (lf 3244369) (lf 3244369))) (node (node (lf 95668720124038) (lf 11677532206) (lf 95668720124038) (lf 95668720124038)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 8707800026287440527368) (lf 140203907735787) (lf 140203907735787)) (node (lf 1144021517937393688) (lf 8560181070686570725444) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 11074084997) (lf 954870336271843392) (lf 11074084997) (lf 11074084997)) (node (lf 7986372647) (lf 9371756724247253647390) (lf 7986372647) (lf 7986372647)) (node (lf 12691760790363645214744) (lf 10402988040) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443580633) (lf 127553281785876) (lf 16443580633) (lf 16443580633))) (node (node (lf 14026907785) (lf 123155503644696) (lf 14026907785) (lf 14026907785)) (node (lf 516143) (lf 9298113870836938735660) (lf 516143) (lf 516143)) (node (lf 6510288977) (lf 15570526312) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 114360215797796) (lf 3522847) (lf 3522847))) (node (node (lf 119309428007063) (lf 7896125281440327368728) (lf 119309428007063) (lf 119309428007063)) (node (lf 57730333810761) (lf 1135006070465953844) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 8559964864919107715080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163))) (node (node (lf 3020251147) (lf 139650057355316) (lf 3020251147) (lf 3020251147)) (node (lf 14430134419) (lf 116553870327880) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 90169349013516) (lf 62129856946257) (lf 62129856946257)) (node (lf 13691543628) (lf 8707800060372300988486) (lf 13691543628) (lf 13691543628)))) (node (node (node (lf 4765048839) (lf 131954482479176) (lf 4765048839) (lf 4765048839)) (node (lf 3825639449) (lf 918821190637289502) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 1130533258238197772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566573) (lf 8560226080294565445652) (lf 8389566573) (lf 8389566573))) (node (node (lf 99516071190675) (lf 9371657641756916432920) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115624304824) (lf 8855247898978539700270) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 891820486613844036) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 8707745998485074772004) (lf 3506487) (lf 3506487))) (node (node (lf 10551816850382935736334) (lf 8855446045267516456984) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 100344827939109294114947084) (lf 9298122882434240004148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 9002758780282980319240) (lf 68727060930637) (lf 68727060930637)) (node (lf 3482023) (lf 129756868477016) (lf 3482023) (lf 3482023))) (node (node (lf 1062944631225090188) (lf 16912449608) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771141) (lf 1144037459110920264) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124957392) (lf 8560262104693537964044) (lf 132507124957392) (lf 132507124957392)) (node (lf 16107462768) (lf 9076843033735778336848) (lf 16107462768) (lf 16107462768)))) (node (node (node (lf 1006739467) (lf 963886874261880899) (lf 1006739467) (lf 1006739467)) (node (lf 1548459) (lf 9371909846634584522782) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 10403102742) (lf 1810525) (lf 1810525)) (node (lf 8523849793) (lf 114359276273686) (lf 8523849793) (lf 8523849793))) (node (node (lf 5838725143) (lf 7527055291976643887128) (lf 5838725143) (lf 5838725143)) (node (lf 125908377247941) (lf 9371864819434403758126) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1071965573368102982) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 129753513033766) (lf 3195205) (lf 3195205))) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (node (lf 61028331806791) (lf 7896125303430559924288) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590605) (lf 8781478916191355863048) (lf 139104127590605) (lf 139104127590605)) (node (lf 10201096216) (lf 9076680890955053170744) (lf 10201096216) (lf 10201096216))) (node (node (lf 1071961176664260750) (lf 123159530176596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 9298167931624653324364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101521842143284) (lf 114358739402766) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 107212987547678))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134993975838007326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 131955757547606) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 1008923970718318670) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 7305793436785970806798) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 1080981569252753494) (lf 1155085) (lf 1155085)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1130511268676403222) (lf 8389369941) (lf 8389369941)) (node (lf 8389533761) (lf 7231952421693516349462) (lf 8389533761) (lf 8389533761))) (node (node (lf 7895918115861830975622) (lf 8855220865286147522584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1026937276495052932) (lf 1144009971320078382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 8560118003799113007142) (lf 3227975) (lf 3227975))) (node (node (lf 3557072901) (lf 11543314476) (lf 3557072901) (lf 3557072901)) (node (lf 100949364644900102929465414) (lf 954868679756595264) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 8560172030501967134728) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 864780748853870616) (lf 9002902921859335503928) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 872488965) (lf 810743601377476654) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 783713201815928862) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 9298167937122211463254) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 90169885884436) (lf 17114783959) (lf 17114783959))) (node (node (lf 11745222791) (lf 1144052856904466556) (lf 11745222791) (lf 11745222791)) (node (lf 12953559221) (lf 1080958476085690412) (lf 12953559221) (lf 12953559221)) (node (lf 8523604047) (lf 1130537658029604902) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 91270471270436) (lf 3162383) (lf 3162383))) (node (node (lf 10330428896601853558792) (lf 8855301930079440338968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57729796874311) (lf 7822284277342989189172) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 107764488110136) (lf 3408215) (lf 3408215))) (node (node (lf 2617548809) (lf 138550143057966) (lf 2617548809) (lf 2617548809)) (node (lf 132506252353741) (lf 9298167925027583557696) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 9002983960264349253640) (lf 140203773485231) (lf 140203773485231)) (node (lf 11678277678) (lf 8707800059272789360708) (lf 11678277678) (lf 11678277678)))) (node (node (node (lf 11074183301) (lf 1135014321366990912) (lf 11074183301) (lf 11074183301)) (node (lf 11437512781245633052694) (lf 7896071241543333707806) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 123709622509721) (lf 1130522262853320712) (lf 123709622509721) (lf 123709622509721)) (node (lf 135256306679992) (lf 7969822183543728963604) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10134659219) (lf 6420178589958019465240) (lf 10134659219) (lf 10134659219)) (node (lf 8523341855) (lf 8855446056262632734764) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 16846274670) (lf 15101305041) (lf 15101305041)) (node (lf 3506479) (lf 134151425392676) (lf 3506479) (lf 3506479))) (node (node (lf 119307280490633) (lf 1008889885857792024) (lf 119307280490633) (lf 119307280490633)) (node (lf 5302231115) (lf 8855355988668131672116) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 7969732104954111623176) (lf 16175145189) (lf 16175145189)) (node (lf 3490145) (lf 118760544075846) (lf 3490145) (lf 3490145))) (node (node (lf 11745452171) (lf 117660629778496) (lf 11745452171) (lf 11745452171)) (node (lf 48933972254741) (lf 963886874261880904) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695761) (lf 108861046964236) (lf 62129722695761) (lf 62129722695761)) (node (lf 1597518) (lf 8781623065464292442182) (lf 1597518) (lf 1597518)))) (node (node (node (lf 10134610055) (lf 112163272900684) (lf 10134610055) (lf 10134610055)) (node (lf 105565532881048) (lf 9371864810638310735902) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 1130512367651176462) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 7231862349700968775702) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 954846693886673028) (lf 7527046284777389129752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1614019) (lf 7822284274044454305838) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130531062973005892) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 8560262117887677497380) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140077751713934) (lf 94568603549726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306155323589) (lf 9372026952319524274228) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 118756383326216) (lf 132507057873101) (lf 132507057873101)) (node (lf 3252619) (lf 134155988795496) (lf 3252619) (lf 3252619))) (node (node (lf 25841409253391) (lf 123158993305676) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117540287063797563540) (lf 1080976068271784012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 90169483231246) (lf 16577880275) (lf 16577880275)) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 878297596391964716) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 138553498501216) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 1135030259721961550) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 7674737325460087685134) (lf 16443547829) (lf 16443547829))) (node (node (lf 11610988677) (lf 1144031961552699459) (lf 11610988677) (lf 11610988677)) (node (lf 2056371) (lf 9371756731943835041836) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 16845668388) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8707691947592964833302) (lf 3219847) (lf 3219847))) (node (node (lf 963857191810515078) (lf 810731501045317656) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98531217785703672605851654) (lf 9298113871936450363438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1130533264412213352) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 7674728331454972461094) (lf 3391821) (lf 3391821))) (node (node (lf 1026919682631049378) (lf 117659287601196) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1712209) (lf 1135012667535769664) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 7674737322161552801800) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 83568118751256) (lf 8781587028970692018232) (lf 83568118751256) (lf 83568118751256)))) (node (node (node (lf 1409392645) (lf 1080962877555081268) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 9297942726354516951070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 9298240000213807661152) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 7969732111551181389844) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 783713206178758790) (lf 98966247473176) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980091061) (lf 8855355984270085161004) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 16845930564) (lf 17114603743) (lf 17114603743)) (node (lf 3375385) (lf 8560036937906308562980) (lf 3375385) (lf 3375385))) (node (node (lf 10268893333) (lf 83568118792216) (lf 10268893333) (lf 10268893333)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831)) (node (lf 3211609) (lf 127555697705016) (lf 3211609) (lf 3211609))) (node (node (lf 7046750217) (lf 112162266251316) (lf 7046750217) (lf 7046750217)) (node (lf 131956429430988) (lf 9372081002112122585152) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 9076842994153359736840) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 13087703092) (lf 8707836088069808390212) (lf 13087703092) (lf 13087703092)))) (node (node (node (lf 1006706695) (lf 112163272884296) (lf 1006706695) (lf 1006706695)) (node (lf 466997) (lf 9371810767442782191646) (lf 466997) (lf 466997)) (node (lf 15101272217) (lf 1130538755527983112) (lf 15101272217) (lf 15101272217)) (node (lf 1024123) (lf 8560172037099036901396) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 7526983234382605828120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226783) (lf 7084360467899201519662) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 16846340214) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 7969822192339821985828) (lf 3424565) (lf 3424565))) (node (node (lf 119309428007049) (lf 8855392002071987912728) (lf 119309428007049) (lf 119309428007049)) (node (lf 1679437) (lf 1008905279020580916) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 91268592222216) (lf 16040960235) (lf 16040960235)) (node (lf 3260771) (lf 134153707094086) (lf 3260771) (lf 3260771))) (node (node (lf 24741897609229) (lf 139650862661696) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 1144030862041055304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 129751768203276) (lf 132507192107217) (lf 132507192107217)) (node (lf 14362632278) (lf 9003074066341757288518) (lf 14362632278) (lf 14362632278)))) (node (node (node (lf 13355901063) (lf 1080976073842098252) (lf 13355901063) (lf 13355901063)) (node (lf 516123) (lf 1144001175227056158) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 1071941932995690510) (lf 1826971) (lf 1826971)) (node (lf 1148555360443678942) (lf 6789149499130388987926) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 954862087250813060) (lf 8264916047727113371672) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 9003074047650059616292) (lf 3408193) (lf 3408193))) (node (node (lf 1843359) (lf 10603790366) (lf 1843359) (lf 1843359)) (node (lf 8707854109071898132676) (lf 954868679756546112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 134149546344456) (lf 130307900154029) (lf 130307900154029)) (node (lf 3416479) (lf 135255768875116) (lf 3416479) (lf 3416479))) (node (node (lf 11142328850567594852366) (lf 14227767374) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9003002018649834291348) (lf 8855392030659290234956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329415221) (lf 7969732108252646506510) (lf 68727329415221) (lf 68727329415221)) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 107213927022636) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 139654889193596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1144052852273938510) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298262528114529304756) (lf 8560262105793049591822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 918828891447050372) (lf 1135030262339436640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150015983770) (lf 7896071249239915102252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 11141341222) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 8560172038198548529174) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 9297969744653746339864) (lf 48929945346069) (lf 48929945346069)) (node (lf 126457193447558) (lf 9298122879135705120814) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 7674737338654227218470) (lf 3408207) (lf 3408207))) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 8855392024062220468288) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 9002902895471056437256) (lf 69826572574767) (lf 69826572574767)) (node (lf 963853888912908312) (lf 9003074058645175894072) (lf 963853888912908312) (lf 963853888912908312)))) (node (node (node (lf 4630814725) (lf 918839888039215168) (lf 4630814725) (lf 4630814725)) (node (lf 3825524759) (lf 7896017198347805163550) (lf 3825524759) (lf 3825524759)) (node (lf 53332287332377) (lf 1130484879457419272) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798361) (lf 101165002326036) (lf 16577798361) (lf 16577798361))) (node (node (lf 14026924169) (lf 10201186328) (lf 14026924169) (lf 14026924169)) (node (lf 4362592303) (lf 1135001672419491884) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 16846028880) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 101166076067876) (lf 3440927) (lf 3440927))) (node (node (lf 14563877015) (lf 1143997876692123672) (lf 14563877015) (lf 14563877015)) (node (lf 57730333745221) (lf 963869282075738164) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 108864805060676) (lf 3440987) (lf 3440987))) (node (node (lf 7046897673) (lf 123157382692916) (lf 7046897673) (lf 7046897673)) (node (lf 16309199059) (lf 1080976068271767624) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 6789068428839538032652) (lf 1974385) (lf 1974385)) (node (lf 1335368) (lf 9076843027138708570180) (lf 1335368) (lf 1335368)))) (node (node (node (lf 1543626759) (lf 117653516124227) (lf 1543626759) (lf 1543626759)) (node (lf 466969) (lf 963857187447832606) (lf 466969) (lf 466969)) (node (lf 1007711) (lf 828747552983023628) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 8560181044298291658772) (lf 2056435) (lf 2056435))) (node (node (lf 46732801155093) (lf 8264852997332330070040) (lf 46732801155093) (lf 46732801155093)) (node (lf 1441187619047702584) (lf 7822230230848925761582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 972878684984377400) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 7305793448880598712356) (lf 3408183) (lf 3408183))) (node (node (lf 1269907) (lf 8855401009271242670104) (lf 1269907) (lf 1269907)) (node (lf 59928551661581) (lf 8265096207105371308084) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7969741112153366380552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 130855843250256) (lf 3211625) (lf 3211625))) (node (node (lf 130303739076749) (lf 14362001480) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470319301) (lf 1144031961552699464) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507124990184) (lf 7969822179145682452492) (lf 132507124990184) (lf 132507124990184)) (node (lf 15033720928) (lf 8707908152260916215888) (lf 15033720928) (lf 15033720928)))) (node (node (node (lf 9740205143286557491204) (lf 131954482479182) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 94905178124558540946620442) (lf 8265105202209998159902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 828743699054944276) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 101165136543766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838675991) (lf 6641611576436974796824) (lf 5838675991) (lf 5838675991)) (node (lf 97926681079912863791333380) (lf 7822338317239982850094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130522267014070342) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 114360350015526) (lf 3522881) (lf 3522881))) (node (node (lf 123158188507288) (lf 117658348077086) (lf 123158188507288) (lf 123158188507288)) (node (lf 8707854107422429315212) (lf 1135012667535720512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 7969822176946659196936) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506559) (lf 8560172056890246201400) (lf 3506559) (lf 3506559))) (node (node (lf 855780147877691534) (lf 16912449614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 9298122895628379537484) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 91268994875406) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 89620801454110)))) (node (node (node (node (lf 1335443) (lf 1080971124496269356) (lf 1335443) (lf 1335443)) (node (lf 103916265447573) (lf 6641611579735509680158) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390102) (lf 7305586274501646270484) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 9961593105863866925062) (lf 1144046257687216240) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8389140541) (lf 9371810775139363586092) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 936839992360697894) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 864774696573861912) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933166964805) (lf 9372080992216517935150) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 8559928836122088685576) (lf 7986864231) (lf 7986864231)) (node (lf 3391829) (lf 8560262118987189125158) (lf 3391829) (lf 3391829))) (node (node (lf 126455515504802) (lf 116559910174766) (lf 126455515504802) (lf 126455515504802)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 9002947931467330224136) (lf 132507192090799) (lf 132507192090799)) (node (lf 10940039198) (lf 8707755023276515573828) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 13221568645) (lf 963877535526600768) (lf 13221568645) (lf 13221568645)) (node (lf 7986274327) (lf 864777994706092062) (lf 7986274327) (lf 7986274327)) (node (lf 12691792317210304249880) (lf 16845438984) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443580601) (lf 129752305074196) (lf 16443580601) (lf 16443580601))) (node (node (lf 1712269) (lf 131951596797976) (lf 1712269) (lf 1712269)) (node (lf 516127) (lf 9371900847131911159852) (lf 516127) (lf 516127)) (node (lf 12986944728738600517712) (lf 16846225512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 118758262374436) (lf 3375405) (lf 3375405))) (node (node (lf 10268876937) (lf 8855355973274968883224) (lf 10268876937) (lf 10268876937)) (node (lf 48933703852041) (lf 1144013269854912564) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 8707538817509052563464) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 129755526299716) (lf 3375457) (lf 3375457))) (node (node (lf 7181017131) (lf 12885491776) (lf 7181017131) (lf 7181017131)) (node (lf 8929188018558074372242) (lf 117653516173384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 6789140486433576091660) (lf 7584211049) (lf 7584211049)) (node (lf 13690830915) (lf 8781587036667273412678) (lf 13690830915) (lf 13690830915)))) (node (node (node (lf 9597689991) (lf 138546787188803) (lf 9597689991) (lf 9597689991)) (node (lf 4362543129) (lf 7896125284738862252062) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 10403037198) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 8560262109091584475156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117110136283283) (lf 6420241640352802766872) (lf 117110136283283) (lf 117110136283283)) (node (lf 565315) (lf 9297969756748374245422) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130512371275055172) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 9002893903664964468772) (lf 3522871) (lf 3522871))) (node (node (lf 10551960965571011592206) (lf 9298167903037351002136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912724082885) (lf 8855446060660679245876) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 101164197019656) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195253) (lf 130856380121176) (lf 3195253) (lf 3195253))) (node (node (lf 1062952877763674252) (lf 17046683720) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307415701) (lf 1135039055815114824) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506990739664) (lf 6051198666989325418510) (lf 132506990739664) (lf 132506990739664)) (node (lf 16107044931) (lf 8707908156658962727000) (lf 16107044931) (lf 16107044931)))) (node (node (node (lf 9597722763) (lf 963886881576763476) (lf 9597722763) (lf 9597722763)) (node (lf 1548443) (lf 9298167906335885885470) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 10067337238) (lf 6510321749) (lf 6510321749)) (node (lf 8523751521) (lf 118757322850326) (lf 8523751521) (lf 8523751521))) (node (node (lf 118207768879251) (lf 783709903281045528) (lf 118207768879251) (lf 118207768879251)) (node (lf 117111747289221) (lf 963865983540903982) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1130534361642156102) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 135251071254566) (lf 3260741) (lf 3260741))) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 44535523106831) (lf 8265060184905422045248) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590573) (lf 9002839845076273135624) (lf 139104127590573) (lf 139104127590573)) (node (lf 13087473688) (lf 7674737348549831868472) (lf 13087473688) (lf 13087473688))) (node (node (lf 1071961176664227982) (lf 131955623329876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 9298239989218691383372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 118756785979406) (lf 16980549875) (lf 16980549875)) (lf 963877533244899358))))) (node (node (node (node (node (lf 1106053) (lf 1135014319085289502) (lf 1106053) (lf 1106053)) (node (lf 1089970077883973778) (lf 138552827412566) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804250415315) (lf 1080981565829988430) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 7674728318260832927758) (lf 16980549845) (lf 16980549845))) (node (node (lf 9887797121270128132100) (lf 1080981565829988419) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056383) (lf 7896017206044386557996) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 1130512368188047382) (lf 8389369933) (lf 8389369933)) (node (lf 8389402689) (lf 7305739397988488773654) (lf 8389402689) (lf 8389402689))) (node (node (lf 963857191877664914) (lf 9297942723055982067736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8412670172895966150788) (lf 7896161322331974303790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1071971070926241872) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 8707691956389057855526) (lf 3293511) (lf 3293511))) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 100948774286038799349235726) (lf 963875879145553984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 8707745983091911983112) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 878307490654584856) (lf 7969930289725995352120) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 1409359877) (lf 1135014320159031342) (lf 1409359877) (lf 1409359877)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 9298239994716249522262) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 6789140490831622602772) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745353871) (lf 86871619387416) (lf 11745353871) (lf 11745353871)) (node (lf 12953559213) (lf 1135001672419442732) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 12349300792) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 6789149506826970382372) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028832560988180) (lf 9298023787849274884120) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 44535120453641) (lf 7896071253637961613364) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 108863999754296) (lf 3424599) (lf 3424599))) (node (node (lf 7046750245) (lf 139649654702126) (lf 7046750245) (lf 7046750245)) (node (lf 15101206733) (lf 9371954901322555981888) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463)) (node (lf 11677491246) (lf 9002947964452679057476) (lf 11677491246) (lf 11677491246)))) (node (node (node (lf 13221666949) (lf 1144019869408149568) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544570589206) (lf 8265006123018195828766) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14564384921) (lf 1130531058946473992) (lf 14564384921) (lf 14564384921)) (node (lf 135256306548920) (lf 7305793440084505690132) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14161191059) (lf 6641539518842936737816) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 15101272273) (lf 16375832692) (lf 15101272273) (lf 15101272273)) (node (lf 3522863) (lf 135250937036836) (lf 3522863) (lf 3522863))) (node (node (lf 12416393353) (lf 1080947480969461784) (lf 12416393353) (lf 12416393353)) (node (lf 15772262603) (lf 9298077846437966217268) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582820) (lf 8560027915313891016712) (lf 131957033582820) (lf 131957033582820)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))) (node (node (lf 15772016811) (lf 123158187999296) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 1008922871206674504) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 114358605185036) (lf 7584194641) (lf 7584194641)) (node (lf 14228414548) (lf 8707908146763358076998) (lf 14228414548) (lf 14228414548)))) (node (node (node (lf 11208351879) (lf 954875276826345539) (lf 11208351879) (lf 11208351879)) (node (lf 499763) (lf 963857187447881758) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 7305649325995941199894) (lf 2089087) (lf 2089087))) (node (node (lf 954862087250813074) (lf 774702704026288152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1630403) (lf 7896071250339426730030) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 8707836070477622345764) (lf 3506491) (lf 3506491))) (node (node (lf 1302681) (lf 95668115193886) (lf 1302681) (lf 1302681)) (node (lf 114912724033677) (lf 9372080995515052818484) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 127552476479496) (lf 132507057873069) (lf 132507057873069)) (node (lf 3449251) (lf 135255500439656) (lf 3449251) (lf 3449251))) (node (node (lf 61026049777679) (lf 131955086458956) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 1135019264605536332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 6789140487533087719438) (lf 16577880243) (lf 16577880243)) (lf 17046683683)))) (node (node (node (node (lf 1597573) (lf 810742501865848876) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 139653010145376) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 1144037459110920270) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 7969885230639977381902) (lf 16443416757) (lf 16443416757))) (node (node (lf 13758472325) (lf 1144031966183538774) (lf 13758472325) (lf 13758472325)) (node (lf 1400987) (lf 864785691287486508) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1130533259848810532) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 9002839852772854530070) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 9371900848231422787630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 7969876236634862157862) (lf 3457357) (lf 3457357))) (node (node (lf 1026915284114751620) (lf 123156845821996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523156041) (lf 1144019866924728384) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999)) (node (lf 954852741401444376) (lf 9002947957855609290808) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 2483134469) (lf 1135006073083625524) (lf 2483134469) (lf 2483134469)) (node (lf 9002857884217955877012) (lf 9371729702649489375262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 9372026976508780085344) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896681) (lf 9002749779680795328532) (lf 16577896681) (lf 16577896681))) (node (node (lf 9597722761) (lf 105563317338136) (lf 9597722761) (lf 9597722761)) (node (lf 16980091053) (lf 9371864818334892130348) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 13288824902) (lf 15101321375) (lf 15101321375)) (node (lf 3424537) (lf 8707610890496253411364) (lf 3424537) (lf 3424537))) (node (node (lf 84122774184073) (lf 963853888912949272) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933703852101) (lf 9371810779537410097204) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 82472499068936) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 129754720993336) (lf 3277145) (lf 3277145))) (node (node (lf 3825508361) (lf 12080234548) (lf 3825508361) (lf 3825508361)) (node (lf 1728595) (lf 112155421147208) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 9003074032256896827400) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 12886237248) (lf 9002983993249698086980) (lf 12886237248) (lf 12886237248)))) (node (node (node (lf 1543577607) (lf 13086867528) (lf 1543577607) (lf 1543577607)) (node (lf 3825639449) (lf 918821190503039006) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638552) (lf 1130481581190922252) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1040507) (lf 9076680871163843870740) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 711652309242986520) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 810743595270570030) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 891813891691561016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506485) (lf 8560118002699601379364) (lf 3506485) (lf 3506485))) (node (node (lf 7969822186296669536392) (lf 9298113859841822457880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 59928820162629) (lf 1080962874132250676) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091)) (node (lf 3309923) (lf 118761215164496) (lf 3309923) (lf 3309923))) (node (node (lf 59926403915789) (lf 13690830920) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974708232082422267924) (lf 1008923970718318664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 134149814779916) (lf 132507192074449) (lf 132507192074449)) (node (lf 14362001475) (lf 8560262142076933308496) (lf 14362001475) (lf 14362001475)))) (node (node (node (lf 13356032135) (lf 1135019269370642508) (lf 13356032135) (lf 13356032135)) (node (lf 1007679) (lf 8265096195010743402526) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678910) (lf 7231871356900223533078) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237015) (lf 8855211858086892765208) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 9371810776238875213870) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 936857584546742342) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 101166210285606) (lf 3440961) (lf 3440961))) (node (node (lf 1581209) (lf 112160789856286) (lf 1581209) (lf 1581209)) (node (lf 8117504253868195217548) (lf 963875879145504832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 7231952413996934955016) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359103) (lf 7305793459875714990136) (lf 3359103) (lf 3359103))) (node (node (lf 91277957943849737030778894) (lf 14362001486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 9371900864724097204300) (lf 1761367) (lf 1761367)) (node (lf 64329148440629) (lf 8560027918612425900046) (lf 64329148440629) (lf 64329148440629)) (lf 810737553727979550)))) (node (node (node (node (lf 1597575) (lf 918828892922937388) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 7084324430306089467934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8855401042256591503444) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8781623034677966864398) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 1144037461594194016) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 8265006130714777223212) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 16845684774) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 8707745990788493377558) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 9371756720948718764056) (lf 31337759301641) (lf 31337759301641)) (node (lf 1035945575395639430) (lf 9371909855430677545006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 6051171642093026263048) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 9002902911963730853926) (lf 3457359) (lf 3457359))) (node (node (lf 385063) (lf 98967723868206) (lf 385063) (lf 385063)) (node (lf 62127843434569) (lf 9298113881832055013440) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 7969930263337716285448) (lf 62129856700463) (lf 62129856700463)) (node (lf 1134990677303123992) (lf 7674737355146901635140) (lf 1134990677303123992) (lf 1134990677303123992)))) (node (node (node (lf 9463472261) (lf 918841539252813888) (lf 9463472261) (lf 9463472261)) (node (lf 7986421799) (lf 8264952079822667284510) (lf 7986421799) (lf 7986421799)) (node (lf 48933972287513) (lf 1130485978969063432) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577798329) (lf 107762072190996) (lf 16577798329) (lf 16577798329))) (node (node (lf 1712271) (lf 116558433779736) (lf 1712271) (lf 1712271)) (node (lf 4362592287) (lf 8265096202707324796972) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 14496784472) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 107763145932836) (lf 3473695) (lf 3473695))) (node (node (lf 101715094462601) (lf 918817892102406168) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166948361) (lf 1008905279020531764) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 7674521149379438624776) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 114362363281476) (lf 3473755) (lf 3473755))) (node (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1135019264605519944) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 6051207673089068548108) (lf 62129856946281) (lf 62129856946281)) (node (lf 589891) (lf 7969930297422576746566) (lf 589891) (lf 589891)))) (node (node (node (lf 4764852231) (lf 117660831105096) (lf 4764852231) (lf 4764852231)) (node (lf 4362543157) (lf 1080950779504295966) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1130512367516958732) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 9002902902068126203924) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122309) (lf 8855148807692109463576) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575609) (lf 7896017207143898185774) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 891820483057057819) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 7969876235535350530084) (lf 3424567) (lf 3424567))) (node (node (lf 1269899) (lf 9298122867041077215256) (lf 1269899) (lf 1269899)) (node (lf 100344827939109294114947140) (lf 8855392017465150701620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 8560036922513145774088) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 134154378182736) (lf 3309929) (lf 3309929))) (node (node (lf 846771849111306380) (lf 15033172040) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 1080987063388209224) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 8707691942095406694412) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 15033172035) (lf 8781695128555888640080) (lf 15033172035) (lf 15033172035)))) (node (node (node (lf 10268778631) (lf 138551552344142) (lf 10268778631) (lf 10268778631)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131)) (node (lf 8523849841) (lf 107762206408726) (lf 8523849841) (lf 8523849841))) (node (node (lf 2080563219) (lf 7084333434206809341976) (lf 2080563219) (lf 2080563219)) (node (lf 97926681115941660810297348) (lf 8855355985369596788782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130531063107223622) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 918839882334961728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 8560117987306438590472) (lf 139104396091565) (lf 139104396091565)) (node (lf 10200834072) (lf 8707746009480191049784) (lf 10200834072) (lf 10200834072))) (node (node (lf 1071961176664260774) (lf 17046683726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 9371909871923351961676) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781667380) (lf 101164599672846) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 918823944785068062)))) (node (node (node (node (lf 1597587) (lf 1135001675037114412) (lf 1597587) (lf 1597587)) (node (lf 101716973625493) (lf 7084333437505344225310) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 9298167936022699835476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783987) (lf 7674521155976508391444) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671480971) (lf 1144046259834699888) (lf 10671480971) (lf 10671480971)) (node (lf 4094074925) (lf 954857684640268332) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 1130517866820010022) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 7969930271034297679894) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 7822284261949826400280) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259987013) (lf 864790089333997620) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 5534689829625983565832) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 8707836071577133973542) (lf 3424597) (lf 3424597))) (node (node (lf 126455045701766) (lf 117659421818926) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192781) (lf 9298122889031309770816) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 9076734907762302648328) (lf 140203907735783) (lf 140203907735783)) (node (lf 10603749406) (lf 9002902928456405270596) (lf 10603749406) (lf 10603749406)))) (node (node (node (lf 10000375941) (lf 1008911880586788928) (lf 10000375941) (lf 10000375941)) (node (lf 11437260579666500304918) (lf 7527136360068471586846) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443449529) (lf 7231952420594004721684) (lf 16443449529) (lf 16443449529))) (node (node (lf 1712265) (lf 138548666662936) (lf 1712265) (lf 1712265)) (node (lf 1040447) (lf 8265105209906579554348) (lf 1040447) (lf 1040447)) (node (lf 15101321433) (lf 15838961772) (lf 15101321433) (lf 15101321433)) (node (lf 3391789) (lf 127554355527716) (lf 3391789) (lf 3391789))) (node (node (lf 12416393365) (lf 9298077831044803428376) (lf 12416393365) (lf 12416393365)) (node (lf 57729796874249) (lf 918833285265195060) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 6125057697579801018376) (lf 7584161865) (lf 7584161865)) (node (lf 3408225) (lf 130855037943876) (lf 3408225) (lf 3408225))) (node (node (lf 11745468587) (lf 112163071557696) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 131948912164936) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 7305649320498383061004) (lf 62129856913489) (lf 62129856913489)) (node (lf 13691805772) (lf 9002947965552190685254) (lf 13691805772) (lf 13691805772)))) (node (node (node (lf 10134560903) (lf 138551552344136) (lf 10134560903) (lf 10134560903)) (node (lf 12953526453) (lf 8265060166213724373022) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 16845488142) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703804) (lf 8781623037976501747732) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117110136316053) (lf 6641602569237720039448) (lf 117110136316053) (lf 117110136316053)) (node (lf 581699) (lf 9371756733043346669614) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130517868833275972) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 7969885242734605287460) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613777399830) (lf 9298239960631389061144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130305886871749) (lf 9298167918430513791028) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 107761266884616) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277173) (lf 134154915053656) (lf 3277173) (lf 3277173))) (node (node (lf 8707709974640019669132) (lf 13690847308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134705007206597) (lf 1144046255204073544) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 6051207674188580175886) (lf 7986913395) (lf 7986913395)) (node (lf 16107724912) (lf 8781695132953935151192) (lf 16107724912) (lf 16107724912)))) (node (node (node (lf 11476770955) (lf 1135023667417153620) (lf 11476770955) (lf 11476770955)) (node (lf 2056381) (lf 9298239963929923944478) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 16845553686) (lf 6510321741) (lf 6510321741)) (node (lf 8523751489) (lf 129752439291926) (lf 8523751489) (lf 8523751489))) (node (node (lf 118207768879239) (lf 7822203197156533583896) (lf 118207768879239) (lf 118207768879239)) (node (lf 1026937276964839618) (lf 1008901980485697582) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906709733) (lf 1130538759688732742) (lf 15906709733) (lf 15906709733)) (node (lf 3293509) (lf 7231952430489609371686) (lf 3293509) (lf 3293509))) (node (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 61028331806735) (lf 8855355995265201438784) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 7305793433487435923464) (lf 130307497500845) (lf 130307497500845)) (node (lf 774708756306296856) (lf 8560181064089500958776) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9372026965513663807564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662549) (lf 127552879132686) (lf 16443662549) (lf 16443662549)) (lf 1008895937332641822))))) (node (node (node (node (node (lf 1138821) (lf 1144021518340046878) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1135024762163740750) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 7969876223440722624526) (lf 16980549813) (lf 16980549813))) (node (node (lf 11610988683) (lf 1135024762163740739) (lf 11610988683) (lf 11610988683)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130531059885998102) (lf 15101305045) (lf 15101305045)) (node (lf 7584096321) (lf 7674674279463350894614) (lf 7584096321) (lf 7584096321))) (node (node (lf 963853893275631750) (lf 9371729699350954491928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 9002839861568947552294) (lf 3342663) (lf 3342663))) (node (node (lf 125906229502117) (lf 11543363628) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465358) (lf 1008911876090347584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 9002893888271801679880) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 83567716098072) (lf 8560226100085774745656) (lf 83567716098072) (lf 83567716098072)))) (node (node (node (lf 2483101701) (lf 864790095440904244) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 8264925058224903012382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 9372026971011221946454) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 7231862348601457147924) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96217938911371) (lf 94568200896536) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980123837) (lf 7822338316140471222316) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 16845832248) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 7231871364596804927524) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028832560988168) (lf 9371810764144247308312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57730333745223) (lf 8265006135112823734324) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375)) (node (lf 3473751) (lf 114361557975096) (lf 3473751) (lf 3473751))) (node (node (lf 3825524745) (lf 105565196386356) (lf 3825524745) (lf 3825524745)) (node (lf 16174948557) (lf 9298239982621621616704) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374758) (lf 8781695088973470040072) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 12080930868) (lf 9076734940747651481668) (lf 12080930868) (lf 12080930868)))) (node (node (node (lf 13221798021) (lf 1144021520621748288) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 8855301933377975222302) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1130533257969762312) (lf 15101272277) (lf 15101272277)) (node (lf 135255501242552) (lf 7674728321559367811092) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12013723795) (lf 7084261376612771282968) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 9372026947921477763116) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 16846323828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375413) (lf 7231952429390097743908) (lf 3375413) (lf 3375413))) (node (node (lf 14563877001) (lf 1134990677303214104) (lf 14563877001) (lf 14563877001)) (node (lf 13758980235) (lf 9371864822732938641460) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 8707601867903835865096) (lf 1925227) (lf 1925227)) (node (lf 3539297) (lf 129755660517446) (lf 3539297) (lf 3539297))) (node (node (lf 8633859947400709554314) (lf 131954281152576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632900) (lf 1080980466318344264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 118756651761676) (lf 7584161873) (lf 7584161873)) (node (lf 14227767363) (lf 8781695123058330501190) (lf 14227767363) (lf 14227767363)))) (node (node (node (lf 13355835527) (lf 963882476215304259) (lf 13355835527) (lf 13355835527)) (node (lf 516147) (lf 1080950779504345118) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130517865209397262) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 8560027923010472411158) (lf 8523800687) (lf 8523800687))) (node (node (lf 7822230218758660702340) (lf 7822194189957278826520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9002983975657512042532) (lf 3350935) (lf 3350935))) (node (node (lf 15100797081) (lf 98966650126366) (lf 15100797081) (lf 15100797081)) (node (lf 130306960629957) (lf 918839882200711232) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 129751499767816) (lf 139104127639757) (lf 139104127639757)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075))) (node (node (lf 11142112669538808283150) (lf 138552156323916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9002984002601856041108) (lf 1144026463994495052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 7231862345302922264590) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 17046986878)))) (node (node (node (node (lf 1138823) (lf 864785697394393132) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 138554572243056) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1135039055815114830) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 7969930266636251168782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758734477) (lf 1080987066810892384) (lf 13758734477) (lf 13758734477)) (node (lf 2056363) (lf 7527136367765052981292) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1130534359360454692) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 7305793441184017317910) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 8264952076524132401176) (lf 13745439023113) (lf 13745439023113)) (node (lf 126458200121538) (lf 8265105211006091182126) (lf 126458200121538) (lf 126458200121538)) (node (lf 15369543845) (lf 1130534364192292972) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 8560172046994641551398) (lf 3490125) (lf 3490125))) (node (node (lf 1026919682161262724) (lf 131952938975276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412365) (lf 7896161332227578953792) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 8560181037701221892104) (lf 62129856929871) (lf 62129856929871)) (node (lf 954846689523949592) (lf 8707836081472738623544) (lf 954846689523949592) (lf 954846689523949592)))) (node (node (node (lf 4630618117) (lf 1144013272338382900) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424645268) (lf 7084360459103108497438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106505241) (lf 9372081019704308629600) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896665) (lf 7231871355800711905300) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171597) (lf 10201137176) (lf 1171597) (lf 1171597)) (node (lf 1564735) (lf 1008900880974069804) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 16845946950) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9002758795676143108132) (lf 3359007) (lf 3359007))) (node (node (lf 10268893321) (lf 1080947480969412632) (lf 10268893321) (lf 10268893321)) (node (lf 57729796874309) (lf 918833285130944564) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 6789077433839769534472) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 130854232637496) (lf 3359067) (lf 3359067))) (node (node (lf 7046897701) (lf 116560312827956) (lf 7046897701) (lf 7046897701)) (node (lf 5839167571) (lf 954875276826345544) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 6051171644292049518604) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 12885450816) (lf 8707908145663846449220) (lf 12885450816) (lf 12885450816)))) (node (node (node (lf 2617319431) (lf 116553870278723) (lf 2617319431) (lf 2617319431)) (node (lf 532537) (lf 86866653675550) (lf 532537) (lf 532537)) (node (lf 761939) (lf 10403020812) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 7674737328758622568468) (lf 2072827) (lf 2072827))) (node (node (lf 29138736029715) (lf 7822131139562495524888) (lf 29138736029715) (lf 29138736029715)) (node (lf 17114325151) (lf 7527082325669036064814) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1130512370469748792) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 8707691955289546227748) (lf 3522869) (lf 3522869))) (node (node (lf 253979) (lf 9371900836136794882072) (lf 253979) (lf 253979)) (node (lf 44535388872717) (lf 1135006070466002996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 7231871349203642138632) (lf 15906726059) (lf 15906726059)) (node (lf 3342691) (lf 127557308317776) (lf 3342691) (lf 3342691))) (node (node (lf 11068532865973856059428) (lf 639048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102762974726248130400518164) (lf 1080981565829988424) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856721) (lf 7231952416195958210572) (lf 132507057856721) (lf 132507057856721)) (node (lf 14362894422) (lf 8707836094666878156880) (lf 14362894422) (lf 14362894422)))) (node (node (node (lf 1122313) (lf 1144026463994478659) (lf 1122313) (lf 1122313)) (node (lf 417835) (lf 8855392005370522796062) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 1148555360443547838) (lf 7305658333195195957270) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2080579607) (lf 9297933715856727310360) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115943860034904130) (lf 1135002771931070510) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130517868967493702) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 107763280150566) (lf 3473729) (lf 3473729))) (node (node (lf 1843353) (lf 10603839518) (lf 1843353) (lf 1843353)) (node (lf 8707800064226900869260) (lf 1008911876090298432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 7305739390291907379208) (lf 132507057823949) (lf 132507057823949)) (node (lf 3383707) (lf 7674728341350577111096) (lf 3383707) (lf 3383707))) (node (node (lf 96218744414351) (lf 15033172046) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 8265105227498765598796) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329300533) (lf 9002749776382260445198) (lf 68727329300533) (lf 68727329300533)) (lf 878300893987373086)))) (node (node (node (node (lf 1335435) (lf 918841537910636588) (lf 1335435) (lf 1335435)) (node (lf 101716973740197) (lf 8264916051025648255006) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 9298122900026426048596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 82473304375316) (lf 8523800679) (lf 8523800679))) (node (node (lf 43433863667727) (lf 1135039058432458864) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 1130511269750145062) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 7674737329858134196246) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 864774696171208728) (lf 48929945346057) (lf 48929945346057)) (node (lf 1035945575395639430) (lf 9298239972726016966702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 6789041405042750504968) (lf 7047274567) (lf 7047274567)) (node (lf 3539279) (lf 7969930279830390702118) (lf 3539279) (lf 3539279))) (node (node (lf 319495) (lf 105564793733166) (lf 319495) (lf 319495)) (node (lf 62128917192783) (lf 9371900858127027437632) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 8560226073697495678984) (lf 69826438094895) (lf 69826438094895)) (node (lf 1135014318682636312) (lf 7969885260326791331908) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 10000343173) (lf 107215269249088) (lf 10000343173) (lf 10000343173)) (node (lf 7986421783) (lf 9297969747952281223198) (lf 7986421783) (lf 7986421783)) (node (lf 53332287234073) (lf 1130494775062216712) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577667257) (lf 118757188632596) (lf 16577667257) (lf 16577667257))) (node (node (lf 1155209) (lf 117657945423896) (lf 1155209) (lf 1155209)) (node (lf 8523358271) (lf 8855392013067104190508) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 16846094424) (lf 6510338129) (lf 6510338129)) (node (lf 3490079) (lf 108862657576996) (lf 3490079) (lf 3490079))) (node (node (lf 119307280507017) (lf 7822338305145354944536) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259970569) (lf 1080962874132201524) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 7969669054559328321544) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 118760409858116) (lf 3539291) (lf 3539291))) (node (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 1144026463994478664) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 6125057699778824273932) (lf 7584211053) (lf 7584211053)) (node (lf 1597512) (lf 8560226107782356140102) (lf 1597512) (lf 1597512)))) (node (node (node (lf 4764917767) (lf 131948912115779) (lf 4764917767) (lf 4764917767)) (node (lf 35737953542169) (lf 1134993975838048286) (lf 35737953542169) (lf 35737953542169)) (node (lf 679963) (lf 1130531059214909452) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 7969930269934786052116) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 9297870665461944008728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559225) (lf 8264952088618760306734) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 891820488761327684) (lf 1876131) (lf 1876131)) (node (lf 3473719) (lf 8560172045895129923620) (lf 3473719) (lf 3473719))) (node (node (lf 1302559) (lf 9371909843336049639448) (lf 1302559) (lf 1302559)) (node (lf 100344237589254090412032012) (lf 9371900851529957670964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 8707610875103090622472) (lf 68726792478797) (lf 68726792478797)) (node (lf 3285391) (lf 127557845188696) (lf 3285391) (lf 3285391))) (node (node (lf 1062952877763674276) (lf 16107044936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510599237829) (lf 1135030259721961544) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124990160) (lf 9002839847275296391180) (lf 132507124990160) (lf 132507124990160)) (node (lf 15033983072) (lf 9003056057440805912656) (lf 15033983072) (lf 15033983072)))) (node (node (node (lf 83572078723204) (lf 139651063988302) (lf 83572078723204) (lf 83572078723204)) (node (lf 1548467) (lf 9298122870339612098590) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130494776001740822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849825) (lf 108861718052886) (lf 8523849825) (lf 8523849825))) (node (node (lf 2080563207) (lf 783709902878392344) (lf 2080563207) (lf 2080563207)) (node (lf 97926681115943859833552900) (lf 9298077843139431333934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 127554489745446) (lf 3178821) (lf 3178821))) (node (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 44535523139655) (lf 7822338327135587500096) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057627309) (lf 8707691939896383438856) (lf 132507057627309) (lf 132507057627309)) (node (lf 10939990040) (lf 9002893914660080746552) (lf 10939990040) (lf 10939990040))) (node (node (lf 1071952929991475342) (lf 117661971955796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 8855446073854818779212) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 107761669537806) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 918821190502998046)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135014320024813612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025317) (lf 783713201413275678) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 9298239993616737894484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 7969669061156398088212) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1144052852273938467) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 963864884029227052) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1130522264866586662) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 8560226081394077073430) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 7896071238244798824472) (lf 48932092846101) (lf 48932092846101)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 81372987424776) (lf 7986798663) (lf 7986798663)) (node (lf 3490133) (lf 9002983976757023670310) (lf 3490133) (lf 3490133))) (node (node (lf 1035923583015338118) (lf 123156980039726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192777) (lf 9371909865326282195008) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 8560262102494514708488) (lf 132507192058031) (lf 132507192058031)) (node (lf 13087522846) (lf 7969930296323065118788) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 11074117765) (lf 1080969474624847936) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544570687526) (lf 864777995108745246) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 14564384981) (lf 1130512367248523272) (lf 14564384981) (lf 14564384981)) (node (lf 15638143161) (lf 7305739396888977145876) (lf 15638143161) (lf 15638143161))) (node (node (lf 114358739894408) (lf 139648178307096) (lf 114358739894408) (lf 114358739894408)) (node (lf 4228243487) (lf 8855401020266358947884) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 16846258284) (lf 15101321425) (lf 15101321425)) (node (lf 3359023) (lf 129753378816036) (lf 3359023) (lf 3359023))) (node (node (lf 14563877013) (lf 9371864807339775852568) (lf 14563877013) (lf 14563877013)) (node (lf 57730333745161) (lf 7822338320538517733428) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 90169080578056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440993) (lf 134153572876356) (lf 3440993) (lf 3440993))) (node (node (lf 11611234443) (lf 12885540928) (lf 11611234443) (lf 11611234443)) (node (lf 64327135158293) (lf 138546787237960) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584211025) (lf 91268860657676) (lf 7584211025) (lf 7584211025)) (node (lf 1335374) (lf 8560262136579375169606) (lf 1335374) (lf 1335374)))) (node (node (node (lf 11208302727) (lf 139646433034307) (lf 11208302727) (lf 11208302727)) (node (lf 12416622745) (lf 8855355976573503766558) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 828747553117241358) (lf 1810635) (lf 1810635)) (node (lf 1139548161054572732) (lf 9076770943156391444500) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 117110136283269) (lf 7084324427007554584600) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 864786790799114286) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 972885282054144068) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 8560181053094384680996) (lf 3391803) (lf 3391803))) (node (node (lf 10551960982613777399822) (lf 9372026936926361485336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130305886871693) (lf 9371954894725486215220) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 108860778528776) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309941) (lf 129757942218856) (lf 3309941) (lf 3309941))) (node (node (lf 1062952877763625100) (lf 116561923440716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330671253) (lf 1144052852273938504) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 82472901722126) (lf 16577896691) (lf 16577896691)) (node (lf 16912769148) (lf 8781713156148537688168) (lf 16912769148) (lf 16912769148)))) (node (node (node (lf 13624254603) (lf 1144030866671910996) (lf 13624254603) (lf 13624254603)) (node (lf 1564851) (lf 9372026940224896368670) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 828747553654112278) (lf 8389402717) (lf 8389402717)) (node (lf 8523620417) (lf 130851950936086) (lf 8523620417) (lf 8523620417))) (node (node (lf 118208171532423) (lf 7895990173451506008088) (lf 118208171532423) (lf 118208171532423)) (node (lf 954875284410613892) (lf 1080959575597367342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443580645) (lf 972891879123910736) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 7674674288259443916838) (lf 3162439) (lf 3162439))) (node (node (lf 3557138469) (lf 98967589650476) (lf 3557138469) (lf 3557138469)) (node (lf 43435743043599) (lf 9298077853035035983936) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 7674728314962298044424) (lf 139104127393965) (lf 139104127393965)) (node (lf 810731499300347928) (lf 8707755016679445807160) (lf 810731499300347928) (lf 810731499300347928))) (node (node (lf 434227) (lf 139652204838996) (lf 434227) (lf 434227)) (node (lf 103367511405016791359471638) (lf 9372081008709192351820) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662517) (lf 135249460641806) (lf 16443662517) (lf 16443662517)) (lf 1080953531370700830))))))
set_option maxRecDepth 524288 in
private def p27262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41d632990748ebb01643ae504d85ce4132828c64f20a1416625290588d170b8c345431180d60c4281dc2e3207541261719048a06f01ac81b50f58a56411a065c1530195179e32985e6838f05ec0e3466b8ca219aa337c6510cdd066e0bc819a86930b9c1a4418f82ee063a0c5c177031506360bb818c833305e40cc42ff85c60bfa182c2e30609154e32a85528cbf193c32f465d8c9e197232dc64f0cb508160be820487770ba41dd418982ee06220b1c15102c5198e327866286030b8c18042fd85c60bf2879c069204543c603490a08ce31944338500f80da403a205c2e308150d961b28300a1df0ec420b46a38b66169a0efc6a30ded07660ec827903bd43b6834872b087543ae0309032a11b00c484650e980c2439e2979032a1cb152c2c050e38eaa0c2a85ac5072169438601d8076a1bf017c81150dd806e1d9a86dc05f0285243601d9086921712bc825476780be01da37fc90d0612242a34dc6ff0ece1a6c0878072a1b305e429a819aa1af1bfc3b3869b00e5408e0bc90228c3714cc30d471b8ed61c6a846c2db09e6423286ac2dd21a90f7e2f0847701920eea1eac3df07a90bd616d82f4833f01a40bc819ea1ab0fcc186472588b21c943b28732a18b153423b50b380da40420a0c1412189104e20990b2a17301ac85c50d3891a0f92189c52905ca01b418950d1806e433e09d8076a19b42fc2a246a38ece1a8a0a1c1432189419e28083db20cd1b763b786dd04e543061c090c12191432e27e854b0b921612864c51d07020c2a270c4e10b550fae096807687cf0f9c22e83eaa18f0a940ea50c5806e01da181c2e30605430e18590c181361a9c38150bf89a216aa85ec46d08ce105a85dc27903e542d617190b4a17314a481b50b789ba137c00f50b580820da418050b3881e11da18ac2e50a4e0c52858c5a70e93187427546fd8ed21d2426646918d221bf2857c54b0b0942b616d802905e942ae2a585aaa153172429285aaa14f1724815506785c6419a852c1c50525428e0149068a14314ac0ce509f85c61404181403d825600f482e509d8a0202fc17180410605426e00280150a160f6418147558df21c02382c7050eaa14fa84cc46706d5425e27085a8a12b14b4315909389c216c23aac7390ea941a616d84f907820bd220fc2e520d1107620e8465083d42460369024a11f0ec420d508d87860bd2845c50b07b241aa2d7c2e30b5d422628f83f70619421e09b908580ba01da841c66f0b611a9e3b186a68ec30024002810082070014081430f85ca0c3a117c067062508ae11782770455186e204830e8213133430d87490ed21d82082c10900220412840c177007e06222c5c0c301c1161e2c584d10b0d41fe0db81ea8323143c0c843d587aa11da83ec54b0b5141ee0618102a0f3133c26885a88b6b3d447a985b51e9d067e29a819ea0ef0b1480c46d58eca1b5283ac3b30bcd1d6e3b4875a8ebb148c185c2dd06151d5e3ab875ca0e70114071507182f214c4275506f867a0c8c61f506d837a07ca38ec7650e3941ae171906980760c0a2f1c4eb0ca6178c23b5067808a0c0a179c2db05e541963b386fea0c7118c23a836c8bc3194c2f0506185b613cc19782f2a0bf16ac0de82928bc3178423b46118c22197a82ec0c301c519c625982cf0ce1416e0a782bb01de057282cc14f057e025c0af46618ca20b24255866f0a5a0a9c24586610a9603aa82bc4ab0ca20b24338505587fa30b634a86b2974b30b45d28ba10cea2e8a616d055185a19e461550558cfa1a0c617505392b2256c3418920a0a3124433040eb8c9e197c33085df0a0a13aa072c0e5001203aa827c1770072143410f818e8d17011417f468980061a2c344504d8aa20d2218bc06b062d1ab6328861d0cde11942f344158eca1ab218bc2e5082a14cc18b504b859a19ca824c50105f9411e2818544833b05e40ce503785ca40da822c4450c8d0c56204831487bb0f4c1ee8476a08712341b8504185ca14a418a46738ca219ca188c2e5062140fe1718177008e007a81ec3b108ed40ee283836705f91d7e0de81d48d231a443af4c6b98da31ac23b440b8a1e011c180431188160c4281cc529206540de205831481030554040472d8eae1cb281ac2e5062140ce1728312a04b0b94812501b858a0b62357d01b0d5d40c61c2902f8d2e1ad2816c6510ce140ae2a585a6a0531a0452450278ca2067c29885350ce5409629b8312a04714d40ce502182f2067a80fc0c7020140760618100a0371dbc39d5019837a07e280bc48d07c540564af868112c1404e1728316a0230b9429b8316a01f05e429b819e8e231dbc38846a98eae1aa2367c48906d91a6634c86cea01b193c33046f98ed21be2390c73b0e2b1dbc39046978d2e1c5235ec76b0d791a5634a8724a01712441b95009854a3ff2395c6f90ed21caa336c6510cd9401e37c87690ea540160de81f4a007136c27085a6a003133c26885a69fff05ec0be82929ffb06f40ed4feb85623faa7fdc6eb0d931dac3644ff985ce0ba423b4ff7875e0ff27fac2171fdd3fce172852f00d60c4a7f8c29b13b13fbe0de82a905253fb606681249fd707fc12045af8a160c0a2d6c5ad09b216ba379c6990de51b1634c86c48d831d6436046bf8ede1afa7f4c3b107c93f9e3748fe58ede1aba7f1c7730d6f1d1435b476d8ede1db27f0c2a903ad) (q (ReplayFast.packedGroup 6 0x446e2af8a0ea23303cc1848400a22f128c1848619084e0ebc1fc5115a0021c5e29285448d8b1b1438b5113807201da888c50d0315443e1a48476a21b0f941f0910b808a1d3a883c503031541ee096907aa1f7140c871c0390319438616784b30cdd435e255866ea1ab019c87350c98b9a15123b7c3c50edd07c603281f089c3136c2704db7804a0cd46db44078a1e101a753c0431d4d409e28085449dd301a40ce4edf80861434111818e9dbb1c8c1fc4ed780820bfa769c50f008e0c12764c13d01c9039e061821d01cd101e02383028807101c201847686cb143c1b24eb1898a1132757c50106cb01041b24ea78a06399e10e818e9ccb01ac81c4e63868a154a716c5290a8938a603390389c4f14ac0cd404b8046012c86b90c89c431c743984df18a1a063a6f7c14700ed37ae22d841a9bd3133c8194de785523ff207dc0fb0195378e02f81989bbb017409a80769bb7017c8504dbd8c1a41d238cc50303190e8638c83a1081536ee05b83709b6f0f0c17a4db58a1e063a6d7c28103b51dfe287818c8ec700e40c4474b80c240e21bac6d304810dbe1b7845f06e907c60f8874a8a9f015c86a41d18bf613aa03ec1d10a9e01f23acc34b0b011d56371873c8d4b1c1418541c789b2160203ec07d038d13be803853e899318341f0443982ae0bce25a817285e30f0c089843883bf122c32d40d789de170c29f409b84420f8204cc48906d5000e75c812f0992000c04c805f2022026c6ee8de900ae01dc010803b006a00dc6f38daf1bb60d3c0ef8ded05e2035c31c8def21be13e41e28df105ee1d5439c42f1925a0fdc1f987631be1077e02b90e307ee408c6f8409b8132017c8088eb9204e3ae409780030132017c80884c90efe01dc010803b006a14ac81081e105e600dc49586a501ae18e431f805303c23ae411587591b6a36ec76f8e251da201e41e2809b03be0bc26dac25916611d6676381111c4d035e6f180d721be18ec1f387591c563ba477383f7078a2f0a3acc3f302262f0c1e08e2c81af035c71281131d951a960298ed31b7a38a43ac8079220e18ec04d8ee10d4a0f1427c86f905ed0bce7328e631b6a0dec02a8079069e0bcc04d477f8132017c8088003099204bc75c877f00a601dc01d80351d6e0dec6db4de39c4e044c76a4db79d7a3ad476b8db88ed3036c065402f805e1da23bfc05f202201dc01d80351ccd026604c8de28ec718cc6f540999d463ae4264812f00061d8c1bd8e61016e026407c80ef12591dbe27c82f48ec743ec3b1476b81e603bc52947639bc6000c264812f1d7243e405b90271cc23adc3a687631d4603bc04c4763925a0fdc1f9876b0ec63aa23b5c92d01f202623b1c6371d611d6676481111c511bfe75d83f51d891aa6352809a81af044408c8e2a8007000c35484c91d72035c31f80031d721324354812f1bba035c846875920ce376c8458def1bd237941158111041a1bfa06bcedd22061daa001c00300be4284001805f2022132475c90e10ec5000e354876f0c7e3ae426486a921f21dbc09780b71cc23adc18c82dd00a6442c7528ea71b6e422c280906700f23abc8358e2104560ef4060802b0222083406b877f0005442e354876f025e3984319910984763b12883c34b069e3b4c882c03b21131404180476fa1f21dbc75c46a99d72132484486a9220700ec0308076a20303e457d50ff88ca131a3a6c74d1d6543f61e28baea1c700bc28b87690eaa0c3276bc02f0ed2145c8714e679b6a399c7328e630a2e0dec02a802f21c61da2354c6a900c2410476b8ed5065e3b8a264c4c91bc543ee8468eb69777017c0ce44c9828e43e4264812f1d72409c5dd8eb71cc20fcc75d50f980c240d2846c0612081132603a81470992410475c90899d6e0c8475d47458966058a353c4ab098d132675c86a700c21322353ceb9206a13260a3874485e71a9435386f90e060bcc264830aa0c313f42e48544a0af18e41f447599bd20c646f3412f8eb2002402e812f020d409e1bd8eb68133015487c87030d4e026403c8db89dbf3b1c1a78dba8ec71d8c76f832f1da53b5e19c832d1dad0e861a583a09fd7145c1854edd9bda0c8c6f4476f9d6e0c8c75e476b9bda0cbc6f3475980ba1d623b4c34f20c11d9632485df0c8d1d8e19183191dad1d6609780768e9f141c18047458e8a3b741918ee28e9b3af40d48ea28e9714c481046a98d523b7418c8ed48d530cb41908ed280071aa4001474586720c8476f43df9ff20f7a3a1c179204d0d9617183648e730b7484446118c9e1842330c66120ad05660a7815882bf053c0af42ef85b60bba178c2db05e10bde16d82f68e6f09247f54161829e05820aec14f02b9056e0a7815a861b0b7418646698c9a19a237ac33321191b6e37a86da8d731bd435c471f8e8a1d0a387c7450e3d1b9e3a2870e8d271b9c349469f8dce1a7a347c7390d1d1c363ac870c8e131d6438446cb8eca1b2a371c76b0dc51a363b5868c8e171dac38546e58ede1b92368c76f0da11c663b187188d431da435044cd8e9e133239ac74d09991cce3a584cc88b31cdc22c47318e661162397c73508b11b9639784588dc71cc422c42738dca09ca370c6e104e51b7e37182728d1b1b7c13940038d1a000a347c68f00051a4e3498002a1f3148c02c837b061543de297830ea1930154864422f85ca08ba0c8c1770321) (ReplayFast.packedGroup 6 0x26c1719025003e05e4649409b8846054c231847102aa32a404d8c7107c60f0c08987910f1a007a04dc15308c611c4071809b01c140960168cb902a6055481f81a51911202619983391952463c65840218d3600b465c80210dea324a380c03b19511bd60d281ab191200e461c4021804232b429b842308d611c4811841b2025153e0d88c888043008463c8cb90a2e0c9c2a780570e021c1c37c869f0dea30e408b80728deb00ec01b8ca90dea31c234dc02d1972313c0a88cb51012409465685170d3630e401d80391952322418e81af034a02f46528c931962052c86f802f0ec2332437b8c7920ca015c1fb830c8d3706c40d9832b035632246528c930086408c6388cc90292014401081510ec231e434d8738a04b00b465c9025233e30e2812c809005a32e401c8c89034a40928cfc1ab204b409464944f589e613d46548047191146760c281d4809f01440278cad2122324a831c1b3036232947338c889013418c0168cb9017a30e440481ab033a324a850d0a11971466e0d98c38a31f141c1b18300a0c700b465c815302aa418c85bc01f214305dc0bc9069991206946495063996200b465c8c4f08ea118c1718ca906da0cbc18ac34f109500b6627847502a6118c0aa8315005a007c17182e5195232b48318cb106da0d3c8c75063862a20248cc8370a0c3173c2a24cff996a0b9465682e3195211ac23184710c7618d466283e11992105c1e083f110f5148e31c865e805b00b465a8177191205e4649863f20c50166302865e805b33fc18a880906e213f401683210a8a173c658402d8846418461c8c4f02ee3224016817919260c541b884fd00b21bdc0d08ca50a4632a4834863b1989148e23184710c760c0c0a083e480b305e464980590a46054c0a890650a9e0c3463c83ed0215418e0d08ca4a0c305dc64481790346324a404c15302aa42da18ac371189e428465483151872418465a83351012418a8ccc5cf232f13f42a248098b9e13f44048544a32707946494809851a0a0c292852b0a52330464981f5195a013c4048c5b00f246460f290c0a0c7428465483151872418465a8335189e32c4831834f196232d42358463098e12e45d85061862a30e48508ca906e246446588331189e0d3c831846b050602fc8c990610c6633048168cc9232b199c5db5193851a0a0c0aa81510a4a14ac0fa80aaa32313f42e7863f0a8a329429581a719250c56850837109fa00dc8c98cb5062a173c2a2852523210c561b890a1232632d46548c4f1962418c1a78315195a0c644e64315a1720c5431f8c79199208dc6525193995200dc6388c4f08c611c421183c307c6464c6589063069e0cb45d75193884613f423584710b9e15142948527195a332420b831b07e22f0a8c8ccc118e232a413d846b0506118c14484710c7218cc31f8cc507d240b46648ca504520f14333820d16ad4286023803b191230e40d190a086e30dc48c88ca9007630e40238c890362068c65c90a1a142324a8c8cc4f197a0dc413d828d03b611d4231847105d60d4c1b99191039a322401c8043187231c48c98cb507c60cd41e18baea327010c63882eb08c611c48c9818b0a1a33141f483c513bd464e01c8c39008609ec14489cd066e32e431f8229066a18e465a518b8a1a462a8c8c46308ea0bac1b98c4f197a0d4c13d828d03b6261267fd0391959205640a8ced067633c240ac325065233fa405c52b20410dc613d828d03b620541b8480982aa0544055437186e209ec14681db08ea054c141846302aa054465e8c4f1982322440581cd06e60b8c00f817903ea324c40481e50156316a1b8c27b051a076c23a815308c6055465e8c4f23223224405837106e60b8c00f81791926137c26b81a5219232e2405cc89039a054c0aa880b06a632a4171801f09ae0c028c8c27b051a076c40ac15302aa20528c7c319109520560c6817709aa007a405c15302aa205440b801e9013054c0aa880b1012007a8c6c0f102b5184624782ab0c21462e10f818aa313167c81945638ac615bc275518785d20b9420c51858a0e14141f051838daa1bb22a8c6550aa211da8c0c2e305ce0daa1acc47d06b145fe2b6856109d545f624a8499173d1c9e34b8726a2f73e846cb831f1f6d42be2e590aea2f33c8c79483351ab545de2a6834887970ebc21483caa2eb0b340fdc623095e19ba0fbc1fb050207da8b9c623083545c62b9836aa2df16848b4516d8c2a19ba8b5c4ab22d30b3481651678da21b1a8b2c2a72019458e22e841a9fc7129c16186191fc5458603281988d8b1b2c1094387812e07ae0f586c5070d425e26d90969fc703e43348fe302c11aee36e86bb039d457e3038226a2bb45640f5515b8a12062a8acc6b70d85455e0ca81e6a2ab085436386cd0dba1c3c22b83ca86b30d0c1ac51538c0e197a8a8c5710aca13aa89ec2ad2279021e0458086a29f0fc41c14087810e007a8a6c46706e1452e0de80aaa2930db48a3c50706054516156848b0cbd450e1a18354a28303741f2513f8daa1aca89ec48b225144ee2858300a27314c40cd513780ca07e289ac1a31ded44ce252809702c144c60ea8509031d44be0ca823ea25b0d0c1c3512b80ca007a36bc6c10dad44a62ba900ca24f15dc04781daa24b40bc1c346df83fe065436f86c103d1448e299830ea2430a1c0eb511f87620f8288ec28103ad))) (q (q (ReplayFast.packedGroup 6 0x4572662cfe502bd33062d085d8995b07d40fc8ca980ca067264dc2030525324e07c815883bb07741164c4f8552313a63cc18703b131c67f382d298bf01041824c5b837a0aa401a8ff503a9314e87090a90ce1313e0eb8217842e0a4a496c4b3059e19ca40ac5a509d520260e08e628f1b1ae427d477f81f212840ae476f81ba0f9a0eec28703b91d6635f86e88b3f0aa40c381bd03ad166e2cd859f09d501ce19f80728a3b125428e4749871633c21acc38f06b11d16250918c88eb112423a43f585560fd239cc529204d00c6018876e8e0f017483d46a18a06063a30dc2e50c35015e02b87388d3f011c3bf4191808e064234ec4890746131a2b2c5a10ce1153e82a815c8a8f1284078815c8a3b10947fb44fb8686120422c447588b61194235c60d22810fd6303865c80f707d40fc807b22550dc61549121044d0d9e1408275062715dc0ed430b8c461912144c57f20a109ce16685a10cd9099e252866f0cd60abc2c6912502bd0916310874884870b3c25986710cde16743a44231859e1d120e4c2b1036e0b4c139823103cd056e1ae836708ed04b6122826704850216252903102b501ce27984ef2145018e02e80c3025a041a027c0052065012e1c08cec809302bc0104035997a0096025803519ae013c03a802100da008e025803519ae013c03a802100ca1424002818d0392018c0c7821f043a01a4024827b08c633e46568c5b004631c46278c7900f20e041bd8025021e330465880730a96172c34e86a10cbe1d64042404f8a9e32e201ac0351871008e0258cf918f232b465c804f0362145c644830b0a1201d43838021189e1a7c002802300e6418c0878c7080c732e40d98ca4809713f4189817700ea008400a82890a4e012c2a585c92161012e6608035062601d461c8371004211d40368cad0512018c0328c5b0702012a031d0f50b9e18cc40a404b8a3a00d418980751872313c011802100920c2c383869f00e60c4c03a8021006a30e41b8847500ca01b414480630c66012c08a8c7886e318d4144c2891991018e01a831300ea30e4010806900d6018c23a878d19820dc40388c5b195a0084031828300d20a340f98381232640921b8ccc1004201246498c4f18b6079403c90c119590a26235828305121494339831309fa01d40108005031e00d461c852b08ea087c753852519820a3414181f50a52118c238863f07ca451c1b8866710110a2618980750042001438c84fd031e00540bb828908e213ec10f83f489f713f41898075004200140c78015006a30e40bb828d05060a24238847500ca066c0fc854b09d617fc2f344759926069c65243f58bce13ac2b2919680eb00fc03a4313806a30e401a81d3191206b465283f506260a3414190d9226e408a189c28308d60fd48168cc121e231e40ba852b02f213f4144847119920c4c31d851b0cce32b42108cc50bce0b741fb85dd09f611d21fac52b02f20fd431f8cfe88eb0424446854709d5074e6498c89034630e2025cc7f18be33346698c53022e012a03ac50903a6063201ac03500ba32a201ad03f09fa00d403a80bd016e11d4835814704f60a0c0a882d9088e05ca03ac035194a11ac23880bd016e008402f806100ea10646568cb518f204641f9892d04660c8464d503f997200d481f8c930352329281fc05f195100d60a2803498d707941c09101144500d601a8ca900ba31e2178c38105e100d66358005006a0082654c0b7004131ae65480bd00ee016c02f8061207e1e3431a846b01da11c42108283051a07cc6588c5b195a324c6608cc918d607941fb8afaa07f41a465c4ca9817a0a3423582830a12413c0c7818d043a074c010805b00be07cc654903f216e152c20585770b5a42a433750b78042016c02f8c5b196201840108049189e32e46568c93198201e41919190a15314b42d5503f88c611c48a3863f07c932a60e9847588ea118c1b6802100b601846588c5b189e32a4656837b207d428605d8372861b142c186503f869e0c645d65025826223ea221c443061d4046253815ea00f14fc803802e9b6f0a0c8164cf999720cac6564cf198c231ae1be837b19f1319637582d296072b8458086791605318623a846b08c611c46328c6b06f2318266fc63f0bb1335e64981ab19712026578819519251e4631e865e8f1b004c00a852507e91cae39d84ba8e03188c20b46f58a62067234dc54b2151162e2fd85e689eb04340b943f589fa0a24238854b09d618ec31a85e687b317ec32f437186e20ca418f8cde86e3335c19a8cf0862b41941f680508137141c04d430d87b20bf2178c05521850556022858a81370d8c857405180a20c32016c54b20e100860168cb9004232948cd802d19720084652809b02ee0bc204dc02d1972008465283f502a6055400f82e3195200b465c869b06e2026c627847508c602f4658836d06290fd601c82f1835e322204dc3330e022022010c2f1005a32e401083710d36026c404813118f2054c0aa90a1003e0b9465683f310a90bc60168cb900421a6c04d81310846054c2358155230e42da04dc0210d36108c0168cb908d611c437a8c932046332404d8c7908360bc4193901119590bc61fa82f1028a30e2178c4f502a605540d88c89207e010c6548c711b6e1cac178409b8846054c235847102a2042c84884168043054c0a881010d36054c0aa8c790042) (ReplayFast.packedGroup 6 0x495e92b8fa9063e3efa92dc17b03ad496618e8d8ca4af0cac19b8f96a4ab3ca46b181ad1d75494e203836e877310cc5d740fb877203ea928c40b05fa1a2c285822aa49f35840d38ef2a49b13fc2818226a49711fc23d8b94a49327fc21988bea1c711f423d89de83bb011c0ee50279d763bd40d18d629e07102c11547698602002c275420184021da2771c50921c503ee10080fa8447102c1114ecd88fe11f44f3422387c6088c1f04eab88fe11ec4fe4ea9a04e3e22752c77f17391fd67da8fcd065636523f9c7f307321fd26a2c50705f9317e2838c5e9a8309fc13a822c9a7b0a6414d899084331abc0ae42178432085a0d9cd45036635040d281b11a7906ce6a281b3035234f26a0cd4103563a926a2cd451d5206840d68d3c9d533c0c0d18d749a8b3b3475581a71a89350e7718d43034a06c46a94d439a8606ac7544ee39dc6367c0d18f1a83bb0aa4020804503b9491e9238eed1dee06cc6a55247a48e35940d48d5aa48f06ac0d38f2aa48b404c26d83baa48711fc23e8b7ea4833f9482d523f83ca3d6a91ecf591b8e073475d512f857244ba91dd2371ac6046c71b52399cf6358c0878e36a46f3ca46ad811d1c6548d624a83f882b30afc0a78158a3670b3c8d951e9891e47a2919c1951cd148c615f85468bcb05442f281628d7b14142c241cf8d7a073a917c1b703d148b60bf8e22a1031a7c8ad908106dd47c612c895883c7118c8f8803482b33f9436886dd02b2078c11e522b83fe4832914c17f164d489e0bf8e60a42339f48ad8e6099ff0aec90845e58bca0a4a539ca7319fd489616781fb020d488e2e08d989c030ac48c14ded828a44d268acd15036637b26f2cde51c0206c468a52218af6487e301865ca36705443288fff2365179606385e5040948760ff913f857644fa90dc14f12e9486624783e0a3cf03bc8f3501f80d2407a8dec2bd23792b0e0bf8ac2a42f44448ad865c82470af425380ef0246057290ac2a700b1482e069920aa427358c6b283271abd178e29985e2a4231acc36a90bea41f1ac4906c1b7053a1a3285fc1ff049a42fa849c4db2125482e35886c9042947166768bf9158a15746154ceda38a156467651c5a38a2b0a1ecc2ad07b148261248c70a30709248c1520783aa152c902c5090b0124b6167865102a23ffc496900ca3ef188c8fb4df59bea282a901c24d048124b62b4892ca40315d48ffc5f50cb947f60ff8212a37b127c8de51fb85da0f3a7fdc1ff04923fea8fcc0d313f10a26156828880b3123c02c51f7887e423a8fac5730cb547ce2bc82448d8b1b143704579892215e28f8c55522c947be153865e8af315e48f6c6030cb5074624890510cbe159c2bc81d0a3d714a427551e98c0a196a365c6cb0dc1479e15d86d11fca08f40ac8193012a07ca8f2c67d1419478e0f98193047947860de8ffd0d43075c01fc03f0d41477e2fe9074a3bb00e40c751db8a0607628ecc6150c8d37b60d68deca307460c39b51d78a5632a28c1d18305a518263048648a3ab00dc070477f85761dfa8e9c6210a8936d60238db4a27f03e42508241227e05727fdc2d31ff6084a2fcc24b049e2c9a2fac1db03ae00fc6f844cb8bf2132c2fa48158b4620528e8cd610b8e35928e7c00501c546fe82e91bea39b08a40218226a39746ac32e51c9894e0b0c0ae5011858640428e3c46502c547162af8bf6a3870ac41694a7381e603bc53941f582f605e40fa51c1a27e08f28dfc225235e06328dec6190cd1429632a90a4a377356c0878e72a3731bd403481f2a36f0a8c80d51a5891a469264dc65319351bd60fc86f503e546d61559152a07b123481e51b3892241442b3892ca3631acc20a8124a35f08942868228a35b06dc8cf512b894210a489551ab844e142444841238d66105409151a98ee619a28d3c03701c5469621f8fe8a34712c40b151a1891a0daa8cfc595199135560d78ef69a9b0b2416c4d3d9a9a34f40d78d54a3371674336519388de11841f15191875e153e250854ea26b464475e91351ac946468c881ab03623a8a496c64f21c219c4259852d1259447688e82d8989f193c1548c4f03ae118c10f8662a32334fc0d28d4aa31b0c14769804103a9461e26e84e30b4d4576006801d01c5183e154860f0af619728a0c5750ba544de1db861f0bfe33c2895c3af0a9d448618e8d8a9a3735ac32c8d669a2f30ec65381b31975345668a8d17035e346a880c6591af5437e222900ea187017408350c1a272436433646ab8da21aaa666c2cd1999167e2b8859e9fef10a47fb50bf81de090285bc4a720b5403e86c900f033201a420e50b181e61864096406589660b3c03250a985564152851c299131941ee2ba83f4a0d3183406e822aa0c714b43154ccd8b4a168c6664ff58aee0762121c6710b32090a496cff901d501960328ff51259389e7768e271e5541562b99050a07f06f416685a104e632b429a9004a04f0d4c7b74fef88b645326fac6831411054e7f3815c8153054c1008fee814f02a40534743832a37d48b08eec833f129482d4065833e1d0c0328230a04b133c85f4ff583e21d0c034816299ff254407c88d299f30a1c13c8226814f029c00f4cf18406179a448c2270452010c0c6488f911e22442754ced8ab62aa266bc2030bfe1ab2485c6231215334e3058642999b0aa47f78fff040613aa664d059057e)) (q (ReplayFast.packedGroup 6 0x2a7e1258e8b15562a7c7bb8b7d066a12348d08d7b01720dca5d0c62d0c6a140412a8ac304aa2d0e319862d0c6a13f428185430a0200a44ac81231556149c32c8f7506360cd47bf90eb1aed2b1628086350c5a2b0e7bb86330c5a18d427e85030a861404014895902462aac18d8335158529ee319862d0c6a140c2a184fd0a0200a44ac81230a4e29ec5628b930be2092c5a14b5b975219dc9478ba096872aac18d83351f0643ac5514ac58c6618b431a854309fa1404014850312b2048c53d825515560c6c19a8ac30cb23dfc6bb8679211a188c6a34ac38c5a18d42938f8321d635ea53dca7b1726095455fcf77156f19647ba4aaba53e3e3a54fcf931f223ddc196833506a63e346bd80b91bad29ee2f8824b1eed25661fa91e9244215e432d848b12b22e845be8b29152e2dc45c982ed02fe10c476a495993ae093c54f8aab12b229ec2188b5495573b4476383c113f52a7e7b88ecb153e05fc55b82ed15552a7e5aa82ed168529ee5618b5a92b305fc5618431156d048e014850109fa150c28186350c5a18cc5d3812312b22a7c53d8c1f10f62d8412a917917b529ee53d8bda954735b41e08d7a953f2564319862d0c6a150c27e850100522e9c0918bdb1aae307c53dc43102de30aa4acc6330c6a150c0148ba7049e3ca2091cbdb12ba01c412d81231ae63dc47c78959153e2fea4acc34d06a63e1405c8dd2824710dc21784351856309488f8c1e8053140427e85430a0618d431686330052048a497c48707c123866ae831b1abd048e944911d02462a94948816d167224c40bf82591d65048e470812324aa02f40b8911d25122a7c948892f073e3d32497cac516ba2fe40bf839b1d71048e0b6928902e205a445e8071086e10bc21a8c23183a29ec31183e7185e0334129812291c34a2450740298a8618b4319802911c22afc1de892f02e205b494d843512b12a7677381a11e3d24be319862d0c6a140c2a184fd0a0200a44708abf125e02f488e8aa30abe2a745d94c1b8cb2361c76d81ad1eed24be950911d125e05c467684311dd524be95083bd251e24bc5ea843502da2562497c433086205b44974abf91c200a428084fd0a86140c31a862d0c663ab4950911d157e372c5e3928f183610dc0b6894a957f44749448f05157e05c48e24abf9e0a44749508677157e157c5d98bfd0856188c5f84f059d16123485091a0957f2a8c563842b0c462afa775cbb30abe2a8a5e7cbdd0c462f3a756c0290a02150c28186350c5a18cc775816d1d5a05c460d4eeb91c200a428085430a0618d4316863302da3ab45e3894b086e094c94f4ead87ce00dc03b8011006e4a440704e8b88da117c1f04dcb956e157c5f548e18052140427e85430a0618d4316863311c1355e09d83e69a8f2d8c2f88c2097ef121c87f83e0957b372c77548e1957a4474470817102da02f405b8bf71d164a446ab8d469d1709648f8893b11da24bc0bf83991d71355e5a18b3712220e6421b8fce9a8f47c45ad4bf79f1e3dd47c48dd509720d3c5fb4d3b9a76351c6bb81a11aad34ee69d81ad034e3ab269dcecf03463c124acc94b12b210c44974abd953e238668d8f2d035a3afa014c50109fa140c31a862d253a34ec470802900662a7e05e8a9d816e0dba470cd3b253a140427e85030c5a18cc0b6855b252e4a3c55e8aa111c210b42198a9f25162a7255ecabd11d610ac21888e92516239a55ec437086a10bc55a928b157934ee27e85430a0618d469d81710d0244746764d3ba53a140427e85030c6a18b469d4dcb9f2606847904dad9eea06847884d3b805200cc05e8171016e1a047a88dcb1e760d3c1968bb0805334ec76c8ecf1dd61a0419a8029024243b269dc1ad0346009c7ba8f931e0a0cd434090f321da045c74540339b5a36146a38d770d0200cc0d08d5721e634ec08c90ed063642446c850ed878243b294ec62d0c664a6c94e52a1a53e3b9c0d68da29dcf1964773529f8cb23e4278fc6591e3d4a7627e86331eb14a6e32c8f5ca5333b940d68f8ea39f00448e7511d854a447294bc08f03b14a5615182d8a5273eb432c8faa9b47368432c8da2a23f121c88f52918546498416c528f874a4a362449099098d4a2e246911ea5130a9c32e4fe9890e10f47f450c5a30a160432a90c4a50f15cc8f451f3a3d243842b391f2a50b0a9c82a5283859a19b2940c17f1d7149fe294830e9cc7159c731519f812e44926f2c097233d345668a8de4a4cf499c19b832b1e6549f60c4818b000a133c0ce5221855a4882649c2bb192549ee14680350aaa09ec0ed41c98d86072236fc2b90dbd01ee0fa807aa4f33d5c6b181ab1de949de920873aa4eb10b45e1c43708662f0a91fcd81065e367a6fdcdfb247e3bd2834c08d0605215642a8bd1084a2f2242ac42b0862305a07dc0fb10aa1094428487b84be41a207dc42b086221ea06cc0d901f549ce6b081a31de529e624c849b092a29e2938cf351ac20c7c7a0526f8a160c12936c2b50a8d49ae0359012a4d314dc2754c5f972a10945ce436986d2317a933cf39063e3d12288c60b0a2107760ee82fe8a23061c2885259a4ae360492c8d9ea4cb35946ae831d1abd3c0e78183e8a4c7133c809526184fe09d411340c5818a038a92dc17724b5085e89a8217197630ec92fc1ab19290ed623f89d884030ed41004dbd840636f292ec3371f3d) (ReplayFast.packedGroup 6 0x1b637e806d03562a8c8488c96954705dc287855719292a866208a9f86ca1a7a036c2e50caa11cc148846908c205dc37e833700da155c2f18a9f00d6018461a8c370476312a54fc6fd066e01b4199832f187605dc172828f08e60a2c2378039031a32dc84381430196007c0438081016632ca204c143029608a2036c6fd06660cdc6f4806b00da018461a8c37188608ec2048c4a8dfb32ec299c1770a0618aa204c6530ca214cc20445578caa194c17292688003155c00086fc953b16f466140e78086039a53dc4f3066e42b21b2c047051e09f41b249598caa0a3c14286510a5e43540f985b086cb0d948c781da8c57195432982e523d51026204862a89e313c4667492f989633f418f8cea8e5b30dc64c831f192d1a463488c4319e60c7c67046918d2230f41948cda8d230c6c19a8c3e887710ec670832f1a0113c664c82331909132e1de844c88770ccc19c8cdc881f342464e823519a10fce1f98323065e336a1f9ccef063a33721f5c6550ca605dc171850f09d50f0e27b83c1069a0bba1d5ccf519c60c7c622437189e613c467442f78a163fa211fc25d2035056615a829703fe0b4c0ac86e88417129c16090590b2e1adc8d44209874e15dc2eb4183812e46b20b3c6511999048e155848b22a5018e164866e806703bc82d824d236100a602e803707d5009e013850109fa140c31a862d0c66059c019802907e6018c19a8d1a80c74a8494c8da2805300cc0b384fd0a0618b4293863300522eec54e8ee503423c72014c1670a0213f428186350c5a149c01480631db22eec6d640638cb23cfa014c167004e18b418d80290cb23d2c29390ea8053009c18d84fd0a0618d431680291f96424455e4029804e0c6c0b381230d0619d4340806309fa0f047a380290a02150c3168633211a188c2078ba5125e2e5a019c62d0c6a140c27e85010246059c3198aab004e2afc19a80330636149c0c190eb1efd060e32c874b1f0500ce880803282cf009c28086350c66059c0c14181a12207ca0b3c20900c600a427e85030c6a18b40b38a9906e206020b3c5030a02009c319862d0c6a13f4014812300c6082410582f702ce08fc0c0c24b1655059e28085030c5a34fc0b3818085ef06b419a8eb4847f18d4316850324c233e4115820900c6009c0148501006e433c02d806100be07cc57581951de20c6c777420b9d7649547ac8f5d0b8a082c7a68b2b06e202e454c81cd1b8d082601385010c6a18cc1278183a2f23c8c794831b0e963c920c0c0270246140427e84ed0c6a18b431981811eb23cec796831b03423d1c8488ef8830306040bf855d039a08fc0c185c51eaa082479a423fa2f206b46ae8d6b04130bdc34884ca8307060c05c8dc083070bdc37d8757099602e46e6413b827643720b3cd5d078235aa031c027024600a428084fd0a86140c31a862d0c660fd48f492210af2196c245816703060824343823f04aa018a11fcb4105da157479d420984121a1c5a9420984aa05fc767855d0d0e2fa20c1c1830d0e2ad20c1c1830d0e2aa20c1c18304aa1a1c543418385da0e6c1d58f6e82cf059c5418a91152a2a3c21882ed1f5a3dc41058ed482cf27040b3855d163e2dec0bf839f07563ae20b3c16705da2c7c5bd817f08623b920b3cfab1db210c49144027805226ec319862d0c6a140c27e85010246060c013868704aa059c8f492210cb6122c5e28aa100c705fc031416782ce19f45ef416797ae07fc1588255052e18543118bd1230644fc0798a5702ce24c2013c67d0d0e08240138b3903be2cd2013c24f0c460fd41158bd717a208fc5e4843b1262018c01380f902ce295a031ced11d8e0f04765402787861cb40318aa30346009c8798f0721da3bf2396ce8307823a3221dc0f308523b2c1e1ce8921e6018c78081a31ae508fe12782b110f624c47f882d30dd23f94936816b14ad08265ef83f51675060e09180290d0626ea091c0290a860824091824f16e1048e319862d0c6a140c2a18501005213f44ac8123030608241e1929307e608ac127823f086a2fe21f9cc1b1db206b46c243c3841218d4281862d030608ac1e183f306360cd41e0843b1b2635240d090911ab110ee868805f00c23c540d08ee087e700a431985270c5a18d4281854309fa14044ac8123030608241e1824f04a6248c1768b7d04560fcc21d862316b510ee187813b25423f021f9c1830c5a18d4281822b005218cc2a184fd0a0225640918209049e094c491831f0276368a1e1c5030a8600a40c18209049e08fe5c9887b04a6248a104c2090a86275a104c62d0c6a14045a18ac28307150c01481831652093c104854303062d0c59b42098a86060c5628b36830718cc31686350a06150c27e85010052256409184ed0c2a0a7c53d8b7104aa2aac0c18bc70be23ddc76883c30cf22f745e78623056207fc10a86c70da21cdc11f83f303463e0c8468aa283070954555829f0c2a0ef41f380cd04123ddc76881830d0a19e417a8bcf0df61cb421d81ff01e608548b38736841319641044a5581e61cda104c2550c2a3b3c342867904122f545e7913f02d6295253dc6330c5a18d4281854309fa14040148959024629ec5d08a9f156e30741258aab1d9e0cb419a817f1f1235dc54b80b903b1307631a850309fa1404319862d0a8600a44ac865902452ade55b820b0cb23b625fcc13b1245)))) (q (q (ReplayFast.packedGroup 6 0xf841e085db17d504ce651806108c211bc0a18c6f07d243f206bc0610a3206a46638ca701ae32dc0a5807681af0f0c37c80d681cf00fc02a838b075616e42c68555071632ac2ea834d1765035e3a980d680ab01b437e8cb300aa01b60008cae80bb42444ac4055a12232540d5805c800301540008cb280ab32ac00083ab007e1954329817700da0154281852509d601cc65f834d109501ce32a864f0b92160202accab00aa0d341a780731a1601d462b4073995601541a78073019701d4628407380da32ac02a834f0266145c1a680730b6600fc62e837b07e501ce00083ab01ce342c099805680ab32ec00083ab00aa039c01f8073197d015e32a828f050a19442d385ad0a6207ca02ac06d195600fc2d980cb00ae01d462b8055189a04ce0f88c51192a06ac0568c3a80ab13cc28b870500a9032e65585b3007e32ec28b84f3200d01b60368cc280e7170c5d9406d80020eac655806d06f2032c01f807301ce342c2de8bbc81cf195432792048197032c655807501ce0d3c62840e786f200041d5803f1759032e00083ab19561744036c379007e195432981770a0601b428183790caa193c2a08581197e01ce1a685b917c501b642684ea80ab01541bd8fea80af00042ed4051816e3162000c06d197632ac0368001084602f4329864f1a2e01442868edf043e464c3094051800202f42118517007e118423783e11876193c3288cc7078201cc5e486751795000605e800100da345a018c51d0e4212ea000c001199618dc65b4001819604fc2d9851f00da00fc230846f196e18f40008ce319d20dc429f85dd0ea61d443ad906500ae320c1788c3d00a200c41de83e90be6010c284865919c900c61f681391d61000631e85b30a3e01b401f813305e204e418984f300020ef407382ef18920bd43a8906500610bd62d9803f0a7d00c628f803085df0ef427985b30a3e0f1429f875120ca30cc018c05107da3ac2000c31309e601b42d9813302720bc431e851f05ba00fc230846f0002010c1f482ef189230cc277803085df42b420483150ded000601f84cf0a123ba40008c490356328a000c4f30bba14fc3a986f90eb629ec17a82ef0be60004623431380da16cc099813905e218f428f803f08c211bc6868c4509f2177418986f70df641943ab805107da0fdc20483e90086142468586590be510261d4844c87ef0ef41e280e718e90c4e27c803f006242b463a83bd01cd04ce30a8307007e11a4327865108de10840998c8707ee13145e88bd30cee2f32099c469007e185423783070842147c279853f0ea61d4437c906500ae04cc2628149099629ea099c0bd1869032e03691d9019632ac09f85b30a3e01b401f84f3062616cc28f806d007e06a429f875120ca015c0998d16862714fc3a890651a2e015c1788c8082670bc40998c76827f01b465d813f0626330a1f9cc6919ca015427986a48627195432885ad0b4e14c464a828f050a06ac61d80b303e50bc601c90868087010c733413f819600fc32886670b762f72099c03900be37ba065ccbb00db02d405d8c510a0602e4142828f03f200fc32a865304fa05dc06581db0e32003400284eb101601b2065c503017200fc2e7906121ea01b62898cc3192a317403c81e505e1017605e8c3a807f017401f840b087601b465740b98a4a432201fc0b900ba01b418984070d2218cc234846f07561314065844d084218fc01f803d07e500fe05c805d00da0c4c203869104fa18fc31c828b045200fc1f940cb817201740368313080e1a4431986390c7e24bc13e828b026604fc114803f019643d439684f1081208ec61a43ab88e611841b6807506d50c4e18980b90086140c0c6808f00ba01b41d5831301723a9c1f9c0cb21ea1cb41f9843b9876102618f8caa87e730fc0d38cce87570c4c05c8ea71dbe0fac83385270c89032e239846101961a7c1b685cf06e50c4e05c805d00da118423780d91b6a415c34840d984fa1184145846f0c1a0f9431f822881970a3c13e8312817302e402e806d0756311467a8325153e340a05cc06d00ba41bc05c832b063a2a8461e40b980da01748378c3f19de0cdc54f8cda80bb02e403680bd00ba017c21d80d907e6032c64c8c8519ea18cc11d8cfc819702e403680bd08760fcc02e805f00b6005432a865302ee032c28184eb0a82102221dc0bd017201b434f83eb08160a3c02d805f00ba09f48938caf08131024207cc7d08d20a1414781f30ca216b40b1846f1976317464a8cc30a4e10846354409864632ca05cc03900da02e426a818f00ee0b8c05e827d051603641f984090c7233d4065cce30632340a05cc03900ee0a3c239827d0516032c05c843b081e2aa46da443b807201dc0368473051e032c05c814701b102e605c80b30101032e01c828b08de05dc00f80cb017a103e01c807700da118423780d91b6a11ac20340d981b2103c67983191a01103e196831b19dd036666d8cdd06423382036c06d187600e4030807705ca0a3c2398177081e02e40598081003e10ec06c90f888770a3c13e8189031e14240ed40cba10e050c065440f80da30ec37e803900c201dc20781470875103e0368c3b0dfa00e4030807705ca1954239829104fa11a4230828b08de05dc2878db5083e155c2f180dd15520f94827840f06722a8c64f4aa9a1161022551c1a91966329c19c814b196d) (q (ReplayFast.packedGroup 6 0x3f943bf875085230a44418475180fa20040b686870fe1170e23d87c8835f0b9417181af22f60c7429fc32b1afd06be17282e31f2a04fc7db407d881e01f40d7853f0ea1155e168817280fb01f40d7823f0d0a1f8a11fc01d001a0b8c174848f0c0a170a0d7c1af0aae112411f4557826603ec0d785570be60b9417187c30f6e1f3c3e487bd092e0e4c18483af06860bb425d8cd919aa1d520d7c13300fa1d7407d81ae8ebb1124178868510b906be0998eab0eba222443a887d10ba125418483af072612ec39d8fe50e2a0fe430a90e104e606ba3aec68500f904ce22281328e030c241c14539885a1abc936407d8f6201f429c846f09ba005416480bd0f6e0bc438280b50e02408492385cd0c6619b2382c01d001a0b8c174825d0c7a18dc070876e88df1124178846e8a7314e40b687048eb716341c14539896a1edc178853f0899139e16781fa80fb14e416481fb02da01f437c84b5089a03ec7a6407d8a7205b429c86f70a72007416492150df2135400684e705c60ba40708205031e01f43ae8d4d054a1d6c31c86330edf0fa422d80628eb70b8c3ad83e68ebb0b8c31d863f07cd01f675c801502d20b24328800d003217642ed8cb10b4202ac02182d7052601f403b80be8eb7138c26a82e305d20f8c80b845b0b1219bc31685da8a731be441b85390fe20b3c23481fb10761c14418830908920b3c0fd883b05ca007400a8785244a03cc74b47058a721fc423482cf03f612d40b2844c8a7311a43828157106e125c37c84230a7220ec3a9c72d09751d4625a844c8e5b1cec7f2877e8e43116c8da470588fe11f4421855710691c0e35790588a73111429c47018b4209cc81181f68dfb125c24d87f88df7034c01946af8d5e12ea37cc7c307261eda37bc2a30d4b0b2434846558caa218c1c9884a8d470a8c348c25d05b119561cc838f1099194e82c8343012e0e3c89245f388fa1ef22f1c60d08921dba2e1c61101c20fa22dec2ad0aea19722d3c2ad225116060bf8eb28aaf0e9c230c49108c114fe0fd82cf0a730b9400e801505d212bc3118101084114ce93680f12361147e0db8097199114662ba91648a2f065475144cb899609fc16c4515859207ea289c16d00ed13e6870817289e718141f444f1894a053c1d7878d24d913be24891b48997181c155822888e70b9c171857f011e402a237c16d106111a6178883088c30b9c171917088770bc442c44198fba19f43f5440f85e21eda204c48b0d4d0fde1fb886b0abe206a1fbc5590ab6205a1f9c4a908310fae7a38eb7039a370a1edc67710850c4e162906c85e30bc418943c39e8a0ccc799431386260f0c172831b065a3d021e1c2e505c60c4c79983211e690f0625484c6875702c470743a1906a0bb441c42f1817a0bc21b8c3711e850c4e17882e505c63d0c05e831286e33d5c18e8f3686273d3418c8f3685e30c4c17882e505c60d9679b831f1e850c5607780f30ff50c4e178833506520b8c1728f3285eb495c194833f066a3e62178cd6305ca0b8c47042ef86360c9c6c1423f8c0a08fa148c309106d0a2e145867b0cee2262145c89d0d02228a11fc2e305d24862099c4af0265085e1998d8e835f201482c8824835312248c0413f866e448209cc2a3047d04ce17282e90e01039e0738863073a21ca073c38f072e21aa06ec4c101b319442558ff8819712ac34e4073899e13642c2406d826a430a02dd26724c9015e1f1913b07c901561ce83971759011e1cc839f07262f8a021cf4f035e3c9a01fd00d091605ca014c48b23dd000601480010d3e0d94659402980020fac6da869f008e0a3c13e828b007e00a429d804300aa422c1ed840b0452052c03b805b00be018489380570c6e14e202ac00100aa010c014853b019636d202ac043007e0004287846108de413c0394043880e0002014c03f0dfa00041f58db50d3e011c2058407008600a467a8ccf0a4e14ac67e8235193100a6147827d00aa0374014807700b6017c893840e80ab09f4145860d0451010e00084071b6a143c02180d9197500fe01f80550dfa32ba02ac03f195e05dc000850f0aae14ec02a403f8caa000417186530a1e00fc83883eb0a6a14ac1c585d90ca232ec6618ccb153a039a01fcc3b007e00041f58db500da14942df8cc2807f00041f5803f026632ec64a852519860de43ae83a10e0504ce29d800100ab01546da40e786f2199c60840ad815a1a7a06bc37b06f231b2065c60d0c9102b6047840a80eb010c869407380860f92036c06f00ab0a3c1488285042e345a017c38b0bb500060369091000201b4299925f1975000602a838b0756000401f828f04fa05dc01785030a66336c61f90fb00e633dc0ed834d00ea33ec5d680ad00a101d632a86530a4a212c2754073800214cc66d850300aa0e2c1d5803f0caa194c328817700ea01cc62a8cfb069e212c2758527232a33f2017c02f00d901461be8c62805f035c65d8c3b019604cc02880cb01ce04cc32a8d0f0a5e13cc02a8651005e1be43a986a3007e14fc28c9091194104ce17286550ca605dc28484eb0a5e330a073c2e50caa194c0bb8ce519ce142429784ea819732ac01f851500aa16f4279853f0ea61be401780cb00a1035e0738c3b197632ac8488055069a170c01c855505ca0e2c1d5803f0caa194c230846f02ee330c29784eb0a1a035c6518133193e) (ReplayFast.packedGroup 6 0xde41be8e0c831f00ec17f41338002322c62881cd197d040e90686ea81cf000464a8c8b034630ea06cc0d901ce2c442c88b1481cf165c2ca8c2681b3302457d8593180901f61d8843d07c1015600685090059014600481028097173c32e4047808e01545d9404986960e641c78055177900661848cd4802b02941659018801b00343eb813300fa0ba4073400d8266006427184d505ce0b8c20784c1098a12f406c80151ff2193c0068049015e175c237836d0b11012600c8050801b003441b818f10ed005620784c5002a012402587c2831f19e443a40d980320362099c0190266063c20784c1097a03666db80d8831f1d74099c41901cf00343d84043895619aa006c1710fae04cc02181710fae00343828473031e19ec07381690f7a21c4403921502da11f443f8799086611a20c7c00d0fb9039e006804302e21f5c07384730e0900761629004801b05b400a84dd00860a94145902102e21f5c03e84d5003a00340b4810100ee0a4416c827f05ca063c83d83db0b86491c03882f10c7208a48ae843f062a34b2172c043054a0a4416c82810032003400a807704121374145902102e21f5c0ea80bb0caa0262148c7b7001a005403b82e505c60bc431f805a8517010c00c84dd058a06f4656404382e21f5c021828b00fa0a441d385f302da0e2c3bd87b7086e12ec39d8fe502d2416c3cf428b82e21f5c09981710fae1f7433d87ea847f0b0c2a341af8e9a08fc0d08d5482970b2433640fb829604d420e404381f6010c42c81710fae19ec3c64043808603ec0b887d7026606bc248828a835f010c07d839f035e0bc427184d505ce0b8c1b58583054e148a0d7c373035d0e7e02180fb016e0b9c171836d0ede0dba1b9c1710fae0e4c1cf887281f705c43eb8015001a03ec0b6807706e60e4c3e1437385ca0b8c938429189321be207dc1710fae01f402192850b85010e0b887d70caa006426e84d5008603ec2eb854481f705c43eb804309c613542c487b705e2108c2f9800d054e063431c92150c7e4a4416c82c70dfa05b41d0404389c6135402180fb0b09010e7a88373003215542e88291035e0bc426a8015001a063475c80770296010a1b9c5550032175c2aa83f7251218e420742919026212c2ae8858835307347a840fb8032176206ec28f0fe1035e191833d1af9014602880d71a0e0e04633405180320b9467d805119dd012e00c82e50e9231840258d04813349cc75c401981ba026400c80fb0fae0e8c0d484890aaa00d406c84610f621f8c33c87ea8033006406ec0fb0ff5006600c883501ba20dc1c6883081bb03ec3eb80990752103c17282e30882111c148401981f61f5c20780dd09960dcc00c8441088e1e243268679100a21b43cb887d111213c443a478990e2223443f8799100e228c43b864b09e111be20784c1015e11ba265c0fb02d61f5a237c01500423fe413e828f0002075200cc0fb0fae103c25e84c10132005400680190c9e44f47fc809300410dce07d816f0fad037604c80fb0fae12ac1d4840f01ba0a0c01a866f0aaa18cc2ed423f9dda069479540fb8ff219fc3d8816901320dcc3fc8499100203ec2f9867700fa11bc1ed8805047e11a693b84ba847f11a421b823e88df0dcc3fc8499100203ec33f87b10be60a9c90a915d08d20e8412e84ca88d3108c178885108661e221d0c4bb0e763f943bd846907421f22234d05b0fdd0e8606980330f3d03ee40087f901f60dcc17282e302da19fc234846f088a0a461d082911f290e861d0883090030dcc32a423f80fa08fc2e147f9813201f43f547cf98e249b23c2cf4f1e6a0c747a046f9892e21da07dc09900fa03ec3d882e98cfe1faa07dc09900fa138c26e85b10df202642e59165091e116c15392890b9a137426a82e5002a0034174901b07ea18c4130863d033a063c20b80fa8df3026403e87e30cee1faa1b9c099074e026423087e3013201f4230837302da026403e84610b860bc437c8015001a0f6c03b8071035e172431c8d990cb2366a2e1c85d0cee21821edc7970cee1e621b9c37311461a1442343738cfe0f6a04cc5c30f9e461c207800d05ce0b8c00c87850ff20dcc04983a501311fe624587f904f640322e1c40f230e1f3c27184d50b061dbc09985c309561f5a3b7c4e309aa1dbc2c243738ca212ac26084e309aa160c17382e31ff20dcc65e83f787ee226440f855d10d91fee0b887d68ff3122c06c47cfa30e1d748c3840f09c613742d581bd059a1f3c05781f309560054811866e8f9f12ac328801500421f3a3f8c00103ad1f3e2608ff88f7b126424d88068f570a9c16c478d826621823c2c7d70266461a3b7c4910b051d7609987d6806303cc018443b8236387a099c43b059e07ec03e843b059e12cc09984e309ba007400a810702c619c405285aa887704cc17982c90d460b2403e843b05b20a9c382c7dd0d021f8a21dc2c9026600740fd800d01c210ec031845b0e0a1dec37e879f0f9e1eac3e4842d0df51c1617182e90e0a0f8a21dc00d09aa063c26e8015033a007407082e30c6e18c431a83e701f70054006807701f6350a099c07d0eba04cc21d475d82da04cc343846885230a4441d475585761d4607c91908b8719447fc828304f619bc317865e8267059409985c3072e0e7c42645c380fa21641c98872826704cc3e784230892170c37e84bb0e76))) (q (q (ReplayFast.packedGroup 6 0x1f643e1877709be004c00d8017075213c4244816b0f3619e43f384ab0ed2040426387a301de11043e587b320261efc055809706123782278c3a90f7205ac3ee879b0eee192c009801b0cf21f9c08084ab098e117424387c50f7e13c48b987ca8fbb1e6c3bb864b088e11043e287cb09e21efa3ebc6830fbd1f263ef868502de1f4a3e1c6850fa51ef624d905a8f4f05ac3e9476f892247d2365c4a9087a131a348c1e51de5170e0bc817b05961f0a291c63721c10b5e343867f1135072e0e58776839b388c6d881cd1c75072e2e187c4826705b416b825d026609d40e544eb8d22148c2758e728a4708ec2918eec8d233cc42918e808b0737cc6ff823b1bbd144e2cb80971fc50b5e09982c505920b1c15787a10fce1e9c3cd87a303fe053c326920d0d6205b485b87768267160c16b864f0ca2089c099881d104219dc40c413385ae05e42898555026602dc073451385ae160c11386910a2618d4665864f0ca205dc3b788a1112620b433d866702fe1b2c44b476f85ae160c11386910a2618d466586510fce139426f84d709d205dc33b86750cce20a4447817f0d9732342e48c8e8d230b5c13e82d88b070b5c13e86908a2705e40bb8cbb1916069464a42d7801605ec009817d002e0b5c1538293006a00842aa905101250b5e16b800b0026144a16bc5830f920b5c15186cb0ede2032365c2a302f205ec009801b0f7a1f5c057816902da1dbc0f987810fda208c08082530d951ef60bc8177039a1ef23ebc17902ee36fc68881a31b711f260bc817b02fa05dc0e982928b0700d42c18ffe8f8702940f945838016004c28982a305ae1dbc2c147bd9a7e3acc0d38ea28edf0b5c151800b003605b40b480e10edd1ede7598d5b03463bb23b7c013003604043bb825923761dba2c1c17702f206bc27284d7105a05b40b888290f6234ec2c185cf0b9219dc04c882f097219b431992548f63002c0098076804b05ec0be82a524b60094149457f8afe0ab492d44839cbe199c72e43bd877a120c45043e389ca137c33783e30cd51e7e420883f0cea21123c6c4df09ae05e40bb87898a8a06ba3bdc619227d1dbe12c8e32892718643a644838cfa225a1f1c2cd0b550ef633c86831135089e0b783bd044e170c3bb422782e2089c3e287ad0fbe121c22386790d061f9c3ec84ab07b70ea426343bd82de1ddc0b7817102d60ef400d800b01c21f1422383db09261f2c21787b287b7121c27284df09ae13a425483b1098e0f8c1d283da8797121c22384c6877b1ddc113801b09be004c3d387ad0f361f7c15a84830be20f2c33c87cb0fce110431181010edd089e113844b0eee089c22083bd084605c40b585c309271e9c3e587ad09261e6a2e1c0d30f4d124e12b8532877b089c22387c4844f006c005816f01c20ef43c487a7044e1f121dec48b0ef5089e3bb81710f5a095c24584df09ae002c00983bd01a61e347218493098e089c1d280bd0c760c143d9903305ea34a2249c4930952170c07887ca8f1b10d43d9478982d61e6a3bdc60507ca089c87f43a389161a741d185732299161612381cb054e1e32113c48b09ca135c32d914507520e942c241cb844e1e9c3c4877b0eee072c3d6879f1ffe194432787e70fbe19dc0b887d28f3f004c00d82c702021e6c0778e7283971ddc3c4801b0016089c070877b02f205ec009817d0f3e0a4c0e587e7059e0b34080879b0f461b2e07781951cd5072e158829703fe002c0bb80170c9a19f433c867f0fb21f7c3e99055227a016424580930f421f1432f80d30bd231cc7128db3042a072c365479f8ca2193c3f386790fbd1e663468c648f2f12bc8fb478d8f1a093412487828f1b1e0412888268f13092c11382530f011dee113801b0026054408081510ef61e043f6825301de31fa3bdc24b1949089e005801b02fa05dc11382250c1a038a3b7d03308391da6255916e8ebb126c25384a518191d360ff92028e93188430e837323d1154e124921c88bf158422f902d08b6119c80682790aa5117e13a8281201a117c2a9471d872244b2339c5a10ce504ae095905c8e0b1c1469a8e8702363872382c7051a4e045472047058222043c6b8402d83f200b40f941f585de35f2053c1f903ea029a37ec5e3081621ea37cc64b09061b8a330c1c51cc518a631085a52505153630a854e87c318a431382e687970f2c2a6854680ab06f40f98ffd00aa07520aac3e502aa0f8232ac4af0cd517ce32684f08ba3122c25484c723d218147f4807d008a463a2e1c2b5236205722cdc4ab091619bc239902c8b13467c82c456381e244aa2a6c71d0d65148e11b82331df513ae74082351cd1138e32f845b08c619bc7ff824489bb0aac30391ca89ab1a7c771836e89970ab41ec9221201a15a417344738a5a40342a580ea88df019c81a44618a9614bc173441980b247a413b82750d5a19b42ce8372881f0ebc24a83fa87ef12a487742198936086425d407f8a9a01fc1a4400d801a47ca1edc00d0ed1074600681d08743003440a40a7801a029a0b3c00d02cd090e006824280f7003403d4245801a0912016c00d00590e7e006915086f700342cd4373801a45fa18ac00d0ac5021e006808685e3003483842e9801a1982075c00d01d50b9e00684ea803f003400f42e5a06613641a442e3a07200148444291895e188c335428b851638541bd8fc28517) (ReplayFast.packedGroup 6 0x167420d841700d640ca1edc2b707b605ac22c83a902de1184240884f10a610a43c344618d960adc20482dd0f3a3ed42e184610f0e0e343c54481890210d4217887889031e3c213879288b30c3c89185ce87b70adc25586cb090e0f6a15bc48108b20adc365834b07cb121c26384650c0a47a45fb910b07c9120623983a90fb511663f486790fc10ade0b587c70fd21204326879d094e0adc22c816f01de1de2365c4410846112c0b5862b8f3a17be3e684f90ef10dee1bd8edc8b9f167402145c38f2a221c27c88028b370bfc17e800524c5161617e8d450a16196a2bfce21079113e625083cf185a49b2239c47309e305ac3ce44e58f7611ce33e84730fd1057e04b815e88e70ad43da839b09560b7416f84730f8203bc252815f02ba025c35a87a50d2e1d6c8b44177859a05da26fc0f30fb11376437867d10d1135e24584c689970dec39183fa82bf0b7416f84a52062057a239c16f0ef111863e687c70942053c17082df08521be42304459829e0b8416f84590d720572230c723079d106617082dd07c703e41fd87290d721dfa1f0c67d11090f3e17082dd01e20fea1e6c3cd089e0f3a1dec2b70c9a06dc14c8798874311043fc439f837a17d21bdc2df05c21b8a1b9c48b0c7a18dc32f827521ad0dae0339040828301840a0431586c63512174c57720110b9e2ba85d685af18d433742d58fd63772130c26117b21a045ef42618cf619d45eb4245814a07da121c9a9115e034c4e8400b80162012113c00b0fe107460058418839b002c3e441cb801611820bec00b07c105ee005847282f3002c26541778016166a0a6c00b0e910036005800c828b002c315413d80160742099c00b0741042e005824281d7002c12240e980160e7a04cc00b06f5024e0058372810f002c18a404b8016021a012c00b05d1007e00580ea8037002c1734017803e002e005801b04c2097c365400b8016009400b881304c2089c00d809302ca1e3402587fc8127005c005881305a2009400d81650f1a1efc025c635095e0f8a012c01b02f205dc2f7401b802e002c4098261044e0b4427281730b86314a00bc00b04c2005c00d80250162089c16b4025804a002c00b801b04c205e40bb8227226a0ef431a84f8804b005c00d878304c2089c0258092803709843278815004a0b5405b88070d96161200bc16d04c2002c086817902ee05bc00b801b0262205c025880f02fe44d440e8e6080970984005817902f605dc156857f03aa203405d80988037201c36587b2802f137c26b817902ee05143c440138b2e147a005c0130016005c00d807704c21ee40be84dd044e04cc3d981471e5202f43e984b91e4d006e00b81450f62005e00d82610f7204cc113804b107a1e0c00b8093826609840be84dd100e0964413404b84c21ee400d82270266012c00b87a702e5012e130817d09ba201c12d82550f01005e0bb8179226a09843dc801b044e03a400580170c7618fc08584b901320e9c2e7804b012647a41fa813d03960732085c17902ee409a074c13302f205dc40788190efa44d412d8807102218fc03884371ac5006e0b7817702f244d413087b9026605f4404801b0b9a1eb4074863b0c6a012c3f382750cd9006e0bb8179226a006c0be82610f72202404c80bf02ca025407482470c761dbc09987ad0f420ac416987d30dd21fcc25b8cc481d309843dc81330f66201a00dc00b02ee05e489a84d704c213c4181817d0f72202432784e509be004c00d8017012603a4248857320aa0e9c1b5865b0bae09d423684670c7218b431d90332106105c0a685c3021513c63dc800b002e4a1c049426184c213c440a801302da02dc4038133054a0b64163801b020205e40bb81af09d6094c125862d25221e02130c4f104c213c40bc87b101ce0b54012481f9fce416a40ec63502ee05e48848ea29037044c08f8e72902f1e0c12f88268fff044c08e8d2c85af1ffc16b481582f605dc863813290270b441dec2d7044e0ef2404c25f09b91ffe009801b101205ca3fec6870ffa220427488288f7f20fc441882b0ffe13a614b87be85af139426f84d709d20b5c409883c8fcf1f4c33f87e69027225433e888e89e313c43d6480d907e20f41ce8832901712a4220869c90134894118480782f205dc3db4805854e0742400d13921b219aa3fdc5d90a96176a3fcc4a907b51fc6247860523d215b42b0865f0c8209dc2a0907505cd18260138608890b12141a184588fdf13fc27e865a8fdb087c6f847eb80120014083403980721d9a03ad04f00e91f8e33f867712491f7e6da836e88331d2430284188fbb390c0878d72835306a46e247c3852e1f72207c425081d011e024804685df0ca4177413f865e04fa365c2ab0f8519ce24386ca87ef10f41fb435f859a19ca03ec48700f901fe1af807e84fb140c8ee40dd84fa0372378c56b1011086e0008c8a827b04f410d80e483931bc40e447dd85623fea0eecd4503b91f6614b8e0088d7112423547d7857642fa3e5c2ad12591f2625783e10cdd1ee615687b88f8b023c7fa479f859a0a4a1dec3bd0f3d1e8614c87a08f8705f40bb915e804b009409947bf856a48243bf47b98aea496a16bc2d7108a19ec41f47b38496093c41347a38776443a2f7cded035d17ae2e581f6844f048c11344cd8bde17ac266479ba2c6131a3bbc24f18e113c63e487df0fae)) (q (ReplayFast.packedGroup 6 0x71a415c433086e2f2c33b8bc8905328b433b8a2a904f2bc433b8aee904b241c33b8904904724cc33b8930904323f421888f6903b38dc79481111cf51d5e16282a520ee0c4c3ab9003200242941784757858a06f437a907700221d5a40cce571b2a043c74e48178cf6235240ac1db0a120752409c6f305a5204614f89c8901f2dfc33b8b80901b2cb433b8b2a90130cfc1998d7e900f05340af801a900b10dc10c46998866034c25d82110d321d1a133c343012e099a288c5110d0e19fc3428c308a23144433b867b174d14465d48681175507760ee851082fb12bc2b4857b02ce05f482548038c16150c32447fd8382006a0eec2fd0a1607723fcc3b1082e01ac84747f792d625c4176896c8fe7125c1a1838f07091fc623f89c88fd310fc1d884af0c461e5c3f3c6550fc33fcc20b47db88f6270207ec41b082e03f487347d9880e07623eac57523d11f4e528843311911d3e01d874e8f9b23542198a6e8f9307040ed479f8ca206f43cf47c7a1223c5a3e0c1310c8d081626784d309a2081482f47bf80de04a23ddc16700f51ee63428bfa8f6b11746f547b3845a18c411242218c820884323453fa2f604fc29f8f948f6310dc2198bca8f5f424486a90048bcf0edc2f347ad88f611f45f647a9832a08f23d3ca4b0cee29223d2c5a112151e8646c867711ad1e763cc8a7f0d022a023ccc6770cf629f23cad0150cee19ec4ae479381d616740a5478f8a4a07da3c6cc150cf630623c5c2ad00b101a603481f2873f0ab42ba839f0b79117e2d0845f22de116c13986210c3a1e1c04991ec8f134884075478781d64a0a3c1c29713610f66910817907b204cc31092828f031874099477d81a604923bcc57b0ad2006a3adc75b0d0e19fc613475b973619ec5cf471d8b2a1c723abd00304091d2630a87d88e67482482c473189361cca344c6890e611cd6501867b140d1cce24b8a648d1f06544ce45f78bee1d5c34744cd8d26028605084cc8d270284349473181421cd2347c0a10e651a26050868e8b3f028434441098142042206ec6791629029e3418679184d026615a82b31449007683b91d70039024616581510aee0aa40de859f1bce326c06e8091013202a4053472f89e22e12386c6810d0a2e6a37ec677140d1be633b8685173d1bc633d8c288d9730a43408c268c5703bc10c45ef8cf619dc612457f8c42010a278c4a509e113e60ca824f1dd913c62ca809720b240bc38e44e589320e3c26ec3430833416404b85972249041e67f905a818f025438e4069818e01a408343e18a5a42ac1fa43cf876e006a1e0c2ad05120bf46a2850b0cb90dee2a0809286bf0e4c25d42e18d2e0e2216fc445226e0fd4303825f0126189432242dd8c9e46d41fa82ab0c0e117422d856d0ac2138c075827f0bce19ac2ce809285b7112412f85e310f61834287864501d61bf42cc86f10d3d0ade8f4843f044e15b42b082718c4a187c00d426b80e642aa0dfc3a71fdd057e2cc845e81430adc05087d482ab07040df910e814302840aa87cd08561ed20aac7c1014212e40aa87af0cfe1a1c3f487db0c4607ec257835f21c20abc3d2815f0f3905560b680a108461de4219842d0f8e1f341d8826b0fd214543cb87af02aa1a143f04155891e18148da815484d71de405084330f8e19fc33b85ee829b167414840a181420adc3ea87cd0f8205343d786850cfe1a1c3f087e90fb612bc8b7862303f61e9487082750f3a41543dd838f09b9053605087cd029a14543f4414d856e1f5433b87e10cf61f6c94287bb242a438c3e3864d02da1de40a6814f07c105363e082b70faa0e3c24b82db05c20b7c397826b0e1a034c1aa87a90aaa0fd2050c2b70faa125420c879d02ca053204ec0a1013a005a135c2db05c20b7c23d857e829b1de407984e5079e0f043e3826b0f5e053433f87e8829b09ac3d786850fc21e7434390e1029a1f6a135c79d09e213e43f484b3058e0b74170849507f61ca436d921500c61f8430a864b06f609ac138874d04821ea4123929489f3485433b87e089e311fc27843c185ba0b8424a83fb0e521ae40a784f902ba09b41e0847f0f8e17be3d784f1a42a1f821e7c3cf09cb0adc3ea44618076451a20fc06124c6107a1e7c4e5079e19fc23044e58fd20adc3ea847b092a0f3c3ce82db05c20b748708615246a1c8c34a871b0e7e0f2425d80d30f5213943f082ab23661eec1c787c089cb0adc3ea868502d21eba096c19502590f3e15b82e105be053c25080f1079e1ca434a86b902ba09b4398847b0fa907ae0db81ea86f70b8416e837a89bb0afc0af42b782e20adc3d744cb874a131a240c345003511863d783e182d21e721e0c2e105ba132a15bc16f0ef205ac1f08461056e1a9c1e042b7856e12243dd4461856e0e941d4846110d10f8621184410c550f063f482b70f760f043328481091213c42f784a90882131a1e0c2b70782121c2448849086a21921e0c6650902108c1e084230cca120415b84dd0cf21b2c37c83e109c91be62b992870af20e8c834928c8d97221c217885a87c712841f145cf985a0fea2e1c5d70bf602621f0c42f07c2222a272c8570cfa217a26ec849085e219a240c2b7074a0ea426e4473808216ba230c2b709ca1fda22cc30f206a133c0028300856f11cc15b87da87b70c0403e42b7856e12ac1ed86cb0752131c22e82910c46) (ReplayFast.packedGroup 6 0x6f4054817d08c600d493d855501163f84331807b030e1804099417d859a06f40be8de71fc2022c0c387ba89bb00cc402851509ba2094414c9770cf625ea412c2c50d46145424d8699242a20a433d9249104a26e2414c49b136a20fc37d89fa8d33284c33d8a0e89bb00cc16286a30a2a201423e84dd12f225ec4b382a7073e485424c901b12c625c4123829d02fe07fc34c8827873225aa26ec033058a1a8c28a88050936137450989b9242a4924412c6fb13fd137601982c50d46201423e82c3104a485426e89af01de10cc10c838f13591376161847d01de13744e8872b89361caa412c47d01de13744ec4821854e406c16281bd0b7a15d441085f48af702a462785550af600d462d8c9b0096028c01648218aea313a402c6770a2a11f44bd80ef05762012361c71f0d8512c615c8195245d0e1e0db82bf068616541c34469836e192c2af82b9032a07fc0bf8c910d750ee60bf86ba806712c428a83b9096200cc47c8af90cee19ec24c8af715ea48544438af3159e10cc90a8af302d21bec5104033877212c441280331042241c58c839d242a2c34219847d02d211a451648218cf62682019c4b1104a0ee44438033120e2b7490a8b0d086605a4516849b0df500ce2588825110e48541dc81691152208424c847d104e12ec1cc8a1f048600cc56648278e763f9485b8964904b0ee441284b1104e11f45788399086e11a40b48828904f12c41dc882508fa05a441482c301de13744134469893611a21dcc3b9112612c244dc55d2235225e2af8c30912b0e5c5f3487da0b22d42438cbfd0d022ffa1dcc871077212c428a89e890e321c425883b902d214544bd4871896214541dc88bf057e1454077880589ba276a329c49b0ca51cae21986fa88af10dc25d43b988ae19ec4f2845709621cac458816912da48541dc8519110e126440288338df626aa402c14f154e2cfc85b88950d611cae25881690cee115c49e8a610e5619dc3cccbe507262ed2395c49917ca41645da8fe5086e1caa26ec3991009115e33d84b10f32485422b883f0932012425d873b1fca05a402484991066251426e88d4906742dc4bb479988ae12c433d8677106605a43cc483389ca303a22bc4b110fa485424c81690a32221c22b883111661374452483187320e3c495445788ae1fde1cc838f139d115e418849909761cec39e8fe50e3621c41a185970b12258c4b387f712e2034c44a8457079120c621b843314a213945dc4519854e16f42ba907b0a320a042fa45198b7a17ec28c845b08ba488483d82a705b24804419863d0382105c418852f003521f643e889691330e641c78bbe912f19dc4bc84e513e504b6129812c912b0b04326922a91273b3490a90e2911f05a4531488d892e1264535488b8ae231e2348cf530d2237e2444c5590aba23ba443c2a70c0e0fd483d86a304ba09fc8d548318a32450422e845b10621ed2438c8b3216e25ba410c871104122164fa905912f5220e4af8433184122064f889a10b2e284243fca230b2228b243ec16909610ee621b83b88f731a1c3dc4833855a20ca16ac13505a912163258484909b425c426479389b21e4a249c2bd092520462888ba48ba30a5c408439fa0f60e7a0acc24902b1072614c81c8892703cc2494539888e174225bc4a10a7112c643f84b1008e21f425b84b90cfe1a144408393126a2f9c5f284e70fd20b7452c8be10df62cf2440c929176e2ed427387e905ba29345d786fb165d21fe258804710fa0e641c7892b096e12e433f868517822efc27387e905ba293c5dc86fb166121f6258887986fa2dd41c98b6686fb0e641c78b6883cf07a41be81e690ef0e3c1ce8b8890eb271c1cb89be90e721cc5be838f171121ce1cb839d16e921c6219899a90df4164459486d971a19dc5c544b189620bca3dfc0cd0f7d21ae24b849b147d217e23e847b126d12c6258885f09ce21a633f88678d0a284a432c43717bd217e25884e70cfe2694258867f09ce27a425884e710bd218e25d886190261d1a42fc6870cfe217c4fa847d0566125c45f8a11056e49244c984bb05321d1c379825105a5217e343867f0f62212e24b89f48f6311f43c588bf142216f483d85e90f6212ec39e871b13fe26e44ed80d323f517de2ee85f6896312c4425485d8d022df2425c4e70dcf272c33b89c8839b07040e644b1937a265c273847d115a12c442e82b7138226fc4e58433092e0d0c32682c10b2e12ec39d873d0e7e1db438884150cd2212c1c18615012a0c1c37389a701ca034c126812501da468c210841d04ea0eb422e879118e61b8a42ec4e710b7271c42cc67b1395215e32585f1049a07fc06991548dcf0fd483d8555130206dc4dd819505da07a48a186e70d85214e5be867b1701214656385591591213e89b860b0035213683c81ca8c5710cc315484990923ae2182c03b0609212e24b912c8b53152c29285c90b51212677981a51e9d211e15d8218908b045474e484389fa476a3e4c45b213116ae85587c90b55066686c81992136190a420c9db086227fa41fc8bb086627ea41ecebb1dea06947ab48338c3e20ca350c6a103b520ee9278f2690733d3479a83351ac1098625a826117b619dc5ee4837981e19dc60848338c4a18c441948358cee2fea419c7790cb920c67328416905f06f41529131201120b691d92370242047c68f41c7899e))))) (q (q (q (ReplayFast.packedGroup 6 0x181402c85550ada09e41ac914303f200b404182eb0b960ecc05f87bf07d120a64c983fd13491156019803100ca1ec424a84548f6319fc50346d380621b4c1cc838f0eb719fc5e046d3806600c433f847d140e12dc4bd44558d0e19fc3d843fd84a20e721d6cfe7073b0a6415982d280cb00c4342847d006621a443390e10aca18545028495085a042c0328d3d134627cc159838f04a2218a032c543085a125423e8571005e12ec39d89a30da203cc09640318da604a4019875b0062019433d839d08fa272c87086151302270c2ae8495085a12ec079873b0e7a1cfc38a870b082a3fdc1fe89c108aa0eb4308848f0c0a0d544d382eb049a3fb41f440318eb61b4c094803300ca0e7433d82ad08fa272c4e1805921c2125421689c10c2a00c2032c6d300ca271a3adc6d300ca1c864e3868113911b4e0b481298252019425a875b02e611f401986d312ee0e744b98495085a485425d89710e761cfc1d780f30e2a10541fe86630c2a259c39080628da71b4c0198a03073a485424d847d10962f0c25d482592ce034c4b8478da052291a3adc0650eb51c363868b9c8eb700cc1be86d312ee1a044bc46d3885a11f40788049108d147653a868114ed0df65018681140904a6019806502521b4c39a837d073a28441ce8977073a03c411f86b30d2a147490a89c68a3b0e7428e89fa8da710b4219875b242a1e321bec82908fa03c4423412980660df409446cb942219dc50745ef906e19ec3408c1286fb1e74078842d08fa0df4450883686fb19ec34088a2825317bc365406582521b4c01990e102d20194076861508fa270c24a842d06fa1cec38a8401137e0c244dd4065a1c219c42cc80eb0a8615940328231016a176c284887910911fde1528d4c8da704a425a86d30dee05ca369c129096a1b4c0b9473192de26b439589ea8da700cc369842d092a11f439882730c2a20943fb84ba904b1cec7f28715104a416c88c896a904b1dfc4b747318fee10b424a847d09761cec7f2873112ca11f42168495097603cc39d86d112ce1e9e0ff87a68e63125482d46d388fa1cc4369827310961854412839908ad2096599810714a51b4e4f6838f08fa27b439886d3086e294c4ce86530b1a052c30a810716651c0e1c787028da71cc44ce88250975073e0db81ff053a05fc3d381cf0da5158e30c85628edb06dc8aa44f381e63982094c0330eda05a48be86e7125204a4308842d08fa272c4e0861901e63fdc34a873f06f904a649480330eda05a4373917d0252272a1bec37d097504a61be842d08fa12ec39f84150e821c2439d87150e22269c12c89bb137e0c24038834307060d04094866705d60bb406683f913820eb424784f2925300cc3b68169138523de21b8b6c913b0964712476d85e600cc53c876d113a4854443897b13721cac4ff489da42a00cc443889d085a23dc4b8896701e6124c485c6ab0cc523de078823f0d661b5434a8493135e147630c851c913b25cc90a8bc3242a27dc37d89b08edb00cc3b6889d140d1db633b8a79140a10b423e876d027223dc7f286d1047e124c51b48a3885a11f454088a318251db6216847d0eda23de39d88990975232635b877323791db67f2876d047e28ac53485972379228e07888a1871e211a44ec97b085a11f40788847071e27d2449c2cf00d208c2335c5fb0cd6167400d4877821615c42a185db0176222a433c2d105e521764d880d313ed212e39d8fe50f7a25ca412c73b1fca20923d3c2b90f4d20ce15486510c0e0fd4910856909c520964f6905912e51ea614c829715151e9e12987a889cb48545aa42458b1a0912029c4e5170900ce029803322ea1e9c402c67f13d11e9e02987a713791eee42e8b7e8f4f1eec02987a71276145433d893e8f4f05a43dd8033058a014c28a87a714c621c43519215168e1cac5f647bb80a622c401980530f761e944f447bb82d21e9e0198053027219dc4f3921509321df64b680ff93be10cc419405381fe014c3be803322ea0e741c788770cfe30423bec03300a603fc1c787a510f219fc4fa47798ef21a1c33d89268ef3257c33f89228eeb139c40840ff8066014c07f91750eea284434389ca8eeb19fc33d89c680a705a402946e58dca2a6c3428ac88dcb19fc33b8a9881ff014c01987a501fe22fc019805301fe05a433f88ac81ff0b2c05291a301da05a43d280ff0dca272c3428a1310960a643d2847d056e0944158924910c51b963d2847d0cfe126431389bf056e270421984bb0e7a1cfc38584150cc6269c1fa855522860bb44dd4663849a1df2313c67f0dcd03fe16580a5234603fc3d286630c4e264a331c2cb014a468c07f81690cfe2604313c1bd0de9061e2ae8ba680a7014c0c388a4842705fc75f4053806645d40c388bf030e19ec45d867f030e00cc31388ad106200cc23e849b0cee014c25d8213242a22d421888ae842719dc45e4053858619340a781e10e761cf47f286c9239240440298139114e22f43ba88ab054e485414e901b116a091c0bf81ff01ea084c36e8211037203541df859f0dca0d0c35446278c4e0e7c3f146278cee208445e458b876e162a300c8670dcd13762198b5688c7027c0518016830f1374179417d82fa19fc3438a7e82fb291c33d8a4a81171e9c33f8685150101ee16684af22d219bc31385a50c9e06f4156807b0ef247fa03dc2ad059a) (q (ReplayFast.packedGroup 6 0x9f44f741cb883a1ed40e5900c8d73025c38e407b938a01ec6fa46a18c460a4422280fc80f7271403d817687b30b341ec845b22d219bc2d187888c1f04cc8b4407b82ca25d45048a0d13de13c44cf82cd0c1e01ec500883307b226cc22d916d0aa5183e0b28975141213c44cf860f22ea2802307c98d053205944ba82b50e6117fe07c88a4882f251c4aa88d70a2624120f5c597012e07aa1c8c5a104e618846564387893a0d0c1c6870084fb0e442528386830b186445b417782ee05c445c4177917205dc13e8185115a1dec33c84168097012c0ec45a991921dfa2cec73f20b10b8615986d6830b22b445c817704fa0b840c244858cf22412170d13d0c1d06161d487770b5206142b8859c84531ae4242418585c2175c2ed85990a8603ac00d90d704fe09d414091df03ae1a840c285ff19e2031422e82290c7e1a9a3bbc77b05360ad4454877711651dee89e88bc8eef1ddc82c459d917e042c452427d917205dc13e859d11591d263e5830e8da7351482485da8b3b105c2ce860f8cf222f22cec41702d6122c1d0859d11490f9622383e48b3b048c4558255116e048c2bfc8ab03fe1dea20bc769117d0b862ce857e84fb05dc45c860f04fa22b433c88be84fb05ac32582e11232238c47c88cb04fa053c35b81c9012e24d2170c8a9115a12ac36988c10e9223a438f84410c460e842c688e508ba0d0c2529059012e105c35a830705c11d2614d82b30e631ddc3bf46d3914a21bc7f286e9049e0e72307c8b902d622e40bb88bd0246122c1d087491159040e159824903fe040c1ce43bd849207fc1de43e18efe164c46441678ce243840a8860f02ce0f820bbc8b902e21b4c0bb88bb114e1cc445481b7116637940b588a48e9322ac45284e9116d1cc6456867d02d6048c39888c111ba23c48ba84e911d11cc60b588a5053219f409182b50e620b4c12488aa8e631ba47f28731117d05de0bb88ba8b5305ac46c417782ee22c213ed059126905e67d08fcd066a365a0bbc6d302ee05e20fad25905ea07d20bcc48b055a0164806865f0a0a0bf413e848b02f21df42458179055a403432f87bf07361e3c05887490b5214ac34887ac8e93122c15681790f7e40343a4884d0a6e1a44454478f90721e4431c853f0a6e20ea3bec4c5017a02d42d687bf0f1e14ac29487ad0efa37ec79e831b1e911e3e02d85370f5a1df46fd8f6106663cf213ec48b02f20ab402c8123201a197c28281bd231a1e3c3df839b100a02c405b81d5007209f40fb852f0e931d247a0831d1e9d201641c84410c7214fc3e5c52f216607dc05190348f7f245c33e89328f1f02f405a88af0f76016c295878e8f7714bc3dcd09103ed1eb647a867d120d1df62ca859312911d2679a85bf0b8e3cf42928f3882ef1b4c156848b0f9605dc45488b309e22292369c8b902e21d24369475b884e46423a4c8ad0d0622ea39fc2b10eed1b5e12782d28da7414c36b86d312ba24f439f85871112251c0ab84f1120a45d44aa810501f239f239fc9250da6414c49e895d0e7e055c25582cd22ea45ac337894712aa041430e839101f213a473c8913016a02ec15480548e7f241427889468e631dfc8ba88b68e3f188c02146d782d6235a369c563124e257c34189608ac7158c33a867d1249158e491867912b908fe2a1801a81ff00bc11f80ff0a9f26f434389e4892f2de43438bf087fb1ee43dd40ff847e00c4017803313c226f424a868513ce0b740e889ab01fe25b4079874921c108fe11f8031005e00cc0b4921513c2125437b877c825b04b436b84b0847f05a4019802f13c210b476680f312da0aec10c89dd07262732024c9ab01a6277a018c02f006201245fe823f0d0e2e0211fc049005e00c40198bf510e2223c90a87ad01e610b45fe82bb112a0862024c031005e012433f8852809305a40248031005e00cc11f867b242a297c5f582c30ac508fe33d8bf0809300bc018867b106900c6018802f100900c6018802f02d226f2018c02f009200c451e8a63110e19dc5304031809200c4216802f01e208fc308888716ee0ebc5c082bb0c32153a11fc049006200bc407813913d203c411f86770d662bdc36a861902590126017896d006629e40178049137a485407f404993d219dc4f3403180662784017c031005e0d6434383fd059e438430a8497092a012433586111066094415880f313f6263c7fb829910261ca2335c687096f1a145074049885a1254870861508fa26d407987370db21c7c02484ba892f00cc018802f08ab1a1c50143fd90ce00c21acc687010719fc508406584ae0a5c169402f81060194018847d00660b7422f81d106b2125421683b308aa438408586150a8615b41fe802f09750ff639d87470da21bcc24b8a5507fa265224bca5512fd115623e8455071e1cc222ac42d092a12dc25d896512ce1d1c1598257052e204a1d9c15f0b4e16f4910878908b619aa1acc1d108be057c168825105e643843c48bc308fa27b44ce849713160e74379838f0e8e12ea041c083071e0e643ad8030810700cc01880650f6210b424a867f08fa12ec39e870b13ea020c30883f513fe15541ac9142810700c433f803300ca1b4c3d8842d08fa125425d84550e8e1bcc41489f51372095c165842d08fa125425d873f082a1cf438d870b014a020c4ff83af01a60f241acc2ed13b5020e23e848f23d2) (ReplayFast.packedGroup 6 0x1a1426f80ff1179137e1d3810b0a8615bc2ed44b390d20594168867f09be12cc3bc44df8556415407f84de8a970aa42bb83a7224e08242ed81c10a8216c228cc685162d13ee33f868516c913d636184ba89c710c44a644e18c1a469226fc2dd117d12ce2778030894746d424880fe893f0e9c04785770fbe1f12249c2b50f9d0dd60ff82b9241a0dd2240c2bf226511e61d390808843456c88385d2883303e48e08c9287b307fc0ca877f01f247021e6c6c10dde0e721e0c36f20860be42404215877a08521dfc14f0dbd0ef61de880902f10ef619683390676360a122cd970fea0c9c6c54215a47e36520f0c045060107366d08fdb03563c72066c17f142d024e27090250c2501ee049828900f5030e061907280f703340b48093019a01ec83d816703c227120b3d07b02cd055e91c87ff1c2e045c68f40cd80f6024c156864f019a055c0de91b7058a15ea0abc07b012641ec0ab40d585020732063c52d003501ee10a80d5012605a41ec807b141a20844f18a0912ea27bc3ae90b703c6164435a87570d2e031a10ac09301aa01ec086921501ca05a40ab83b30a3204145398e1723f2217456b8a351696144c5af40e1800a03820abc9e31412267c4ba84f113dd03d610a82ed086a1b3438783cc81ab27144d9807b021a024c156825701aa15d43ea865d01ca47e41e080f481ab024c06a897502ae078636b8a0c82af0ab432782cf096643843c485690382179405781da81eb278c4fc89d5086a0bb4724863d1c7903560ab80cd89ea01ee049828902ee05b44e2809300f60e7c07a89e280f7024c144817702da01ea049c0cd03c20aac82a898d03c2033444389e3077e271406a8251053203340f082ab00b227e41de82bd236a116c22e83f50ada15843038245140244dc13880930a82190421189d500e20bb416986ef0dda1c2420a812701da1084183827d06810916128849f0c3203cc7fb87290d2a1bcc36d8771073a42c48de899f032609121dfc4f501ab05dc0b283bd019a07840bb82bd05be0aac02c80d514ba2fa45f783bf1761035606681e1077a05dc0b682bd05be0aac02c80d5148a2e645c88b6f077f03e430c875a877b03340f082dd141907864c680cd03c20ef41df823502be2b5c5af8b4b00261cc21dfc1e102da2c9c08680d516810ef60f08165053a03340f0816d083219341df84910ae608d490d865b0bd20af42fc83bd15ce07fc0db817f0d890ef64ba83bd133d114e12a8580883303341df8a0d02bf12442b9865b0bf6415413a857902be03ac8cd801a877f07840b689c503c205b408680d513c507864c689b3019a078490a80e5250a05dc90a82a7242e0efa0f0c9b3138a033445c8419056e07445008a0d0c32078220cc8b904c61062227c49301e610a4485441984ae03948fc8e3287bf15842b6809304e2162a13ec9e313de0e344ea4235892215cc1d385790b86196a0f4ce250c7a38aa066ca0903d205a406641e983d205b406641fd9e56441c75941e9931a25d40b983df02720f7c0fe82bb02e609f412e83f5236a1244039907d141a129c85b86b50d6e1b043b9899f036e164c33481e9046a3cba1efc173054e22e490a921701ca26cc1dfd1f924590e0616287aa83fb033416486a303f909f62778176819b03344e241fd931a07f44ba8203070107f60bb80cd12ea26cc4e289e3059209f44f784a5020e18540a5866f0b46116c8b286bd23dd049622783fa819b28244c691e5024a033410189e2824b479420c81fd077e106424881fd09660544092810d0c9e139c00690e10ce215e4072852d01d642ac1a2865b0c620f7c3178231016220b220cc0cd13c50efe15591b283fb04940868556824b04940fe42778af20164224860523d209dc13a86ad0ace03ac00d866d0a4a19020fec71d1171049633e8a0d024a45d41c0412585a201ec24890a3236a0b4403d81fd040604920fec2b505a201ec16986e9040607f21c0c99f030627ba101c2cd0af2080c09e8277070204cc330801a870317ec356420389b216943c34125849204920fecfe50efe2c3c0c18c02824b2b5c0c18b4a819b28244c680cd23c903de374845324810336168834b00f603dc27382cf21c219c430a82990c9e07841fa82ab0c22181c2a584e30a12185450089f901e60ac4128842905a61ba437686d1082a090409281fd019a1eca0f0c9b309be280207bc2d1069613d403d40f581aa01ec0bb83b3133e275450689ef071a0d0c38e89ef0946106206ac07b02ee1b8406a80f4805b0a1c101802c81eb117c50689b30c9a0fd48da82df0c2211e481d8a0113f2275424f83af05da27bc3a483430612445c66a872481ab05dc4c6871d0dc201ec1248701056207843e8817f07020adc4fc81ff094e19340a782970f860b4c37486eb0de63f9436e86c9239240440dc821101ee03d406a83bf0b3e13ec3544381840e280430c80f90e6e1b6436a86b70ee2324c8de80950b1a07dc4f790b324fa0e0475b470188be2832370c99f02ee1b844d982ab04be01644fc89d524a20bb41278f228dc31c044c646df83fe193436f86e10cce1b54897470182ee01ec3808a0d0c9a059490d8102877b053c1de473182ca28d238ec16512e91c064cf898d0e020b744d9470182ca25d4124839d0dd23f9482c89ee875b0eb482c407b93c6271403d86d78cfa282213ec99f131a))) (q (q (ReplayFast.packedGroup 6 0x19dc3528c26887f060c3408c06886f13bc251893886bf280c4c5818313d909ae1358a5b02da0d7a135c4ef0a390806100816d01a9098625b86988473025c4f8420181aa08e403182610a2a00cc1358033250a08044159249104619dc27142019d5608044118437129219dc4a34437893641641c986ae84033aac15f84370cee10fc6008201179510fe15f89f50b62276a21bc2bf086d08060778200886f27cc4fe85b113b109ae24683b104ba183421f84c90a961a7c948426180c600cc28a849904d610dc27a861104c113d624c84ef09ea1a0433b888289eb219433d851884d7126c13586110bde41647f282610e760e4c25d847f0d3109ae1358657096f1a04365449989de1e52135c49b09de17bc75590591fca1cec25d839707262f6a11cc0d502da08e20bec17d0b2e165453f417d82fa29aa11cc0d500c6059c11c803309de145412e82a30d4609fc2ab897b04d6108c25b88030c1a224222bc5d70bb20dfe2a0808684d719dc24c830b1432295c534859709e908e601984ef0a2a1e720bec59314cd0356031816702fa035411c89c304d625cc1bf825f08ae1a146038097049e1d0a22bc2dd0f610dfe01788b686bf00bc468426b82fa035411c89c304d61a145f9426b85ba19fc5fa423981aa05f4031803304be08e486f84f8847300cc22283fd05be1b9a06ac17d00c60dfc24d80d509de09ac342867f1852301c82c8fe50e7608e42a682db12aa2f441c984568473301c11c8bd110aa0d7a135c4ef057e2e7423f86f9170a18ac16d891f01de09ac27082188c572e3c2778b9d08fe126c5c290591fca1cec5b68393086212ea270c39316d908e623f847b182d03561bf817d00c608e433f86852152180485483fd01aa10fc3154239a1520afc270886d0a96025c82c86e50d6a1b0433041ed847207b206ac2a9224e023c44580d48cc306dc8ab462ba26e0afc311814d0cda0a442c685990036150c6698247079a23bc5598aa5157216c61c985ab88f618aa270d137029a0a4404385990036150c2704561a2b212c2270c3a70bb50dfe0be806302ce42a41bf8a430d0a29da1bfd0a9011644dc0fd866d0c46053414883fd06fe16342cc842309c2213c00d85430c86091c2ab85610d0a28641e6c3cd096115864358a3f1476285427ac39309ea12c22abc28104ea449a25bc7d3086210dc46743fda26e188c0a682910b32213c00d85430c810c2e23f8978850716c429285da82fb018c0b38283140612dc019817d061614441fe82910b1a155c3428653181d155e3298b88861712dc019825f0c0e0c2c041c083138d05f612f817d0aae125a25bc4ef096e271a24bc78d0d0a29f2141c68705061c3452184ef0e5e125a141c6810d0e0a0c01985610b560ff42788b8a8b5700cc12f867b0d0e181c18589ca8ac3097c3c6817d0aaf181c18542838d021a1c296865109de188c25781fb05221e3413a8283055e15845ca924b0aae249412f84450c8e14945c581831532023c2d545578c560e5c5c5454d88fe281228ccc1f08662572270c47f08f629c21bfc4af0c461e5c21f84e10ff24072031c0631329036e212815c80c7036c0b6806286ef0aec0aec0f90431036e031816701b611fc32586850d0219dc50e8ae915da0b6c3368ae315ca03e415d83af084a126c0a7815d04321ac435986e30d2a0ddc1fd40db80c6036c3088aeb0a320b6c2ab40db80c6059c06d837f0cc22bac15a85190aae15343368b1301f20864580839315dd19b612f814d06160a44334c599109d198633082dd132e19fc4d24661932e1a1c4d0430b888a0c2a2a6cb0b08622bba28cc51915d50dfe50e8a2b0cfe28b416e86871451036e23d899a80c7059c0318a1b11e6036c1bf8adb08fe19dc56e851515aa2b4421680f1057608641c98acc86ff0dfc03180db11e6059c50d921515a64a1456c867b15ba145456a826d15a10dfe06d82d100c623cc0b38129159d09b61d780f1086611ec24d814f072e12ec10c873b0e7a09b47f287150dc60dfc3a240db80c623cc56586870cfe1a1456c8add15b6057c07f406382ce18c4151825d0cc2230c0318903110e241433b8d4d120d018e340867b120a241c8da92150a2a116c47e80db11fe018c1d782bb01f21532330c6310cc21bdc33b89a48cc3128c4d1463182ce0bca1bbc37715c115be1d3856e84030e4c10c416782d208040b389a68c5f26dc34089b48c332d8c33b8b608c2706bc3b192468b4719ec4dc44b3937219dc4db420182ca168c0b38169115a03fc1008877096509ae21688f6840305a413586130e41027611882010139184e26f80fe8bf3249434089228bcb2e243408b8a8b4705942d1437f86fe103a2e1c9bf072626ea296c511092214b22d2c42508562daa2d1c16702d222b401884ef0dcd167e321871924c1164621288b4858f0b1c3514581885a10944a7416782ca059a2bdc9b1084a26ba0b3c1670af603fc455457b8af6059c2c0868702be26d22c0c57b02ce1a1c34284df16c115ee0b3867f137115be047857724a61f1228cc6870a3114b68da851081b714b421684331609032610080db0192434a2abc67f0d0a2c6a296c8fd084a23fa259c08f05524384338852d0b55059e259855702ce155c135c2dd0556181c32e8671236609aa2abc5570cd5159e343868512b9158681e843f0ff2439c85e455782ca) (ReplayFast.packedGroup 6 0xe7c17341d189f620320aec12b05dd04ce06989c0825704ac21c812b02ba04cc22f815f03a203fc1548297042e125445488b50932109412482dd097504ce0ae8685025604ca16ec2b310c104ce45e813312f10576095815c8547059c28e415d915a25a4099c4df01fd04ae09982dd02be074409582a302ba0fb4274857a82bb057427489ac82bb0ad40ae838f09d226aa0aed0e302b90a8e87185a510f20dda095c13302be074487183b308be0b7424a852302ca0c2c151812b09750c2e3a386f312c625944b38249073904ce09983910d0a0c2c1a581c3056a1dfc359869507de0fc41da89f301f204921f8c3ef092a1dfc7f2873b0dd21acc34a86b50d8234f425d83f105c22c021f8c2b5072614445778aa505b6025c07c8bc920fe0de420743ef87da10ac42a82db0a210c2e1a58d3d02ca0c2c0e18a2b14d2125452b842b072612ec3a386f305c10e4609985230696070c4df839107262b7c5469059012e1ad436083e687231fc41c2c9bb092a10ac3a9434b874e11ac2b741339d9a0d2c1c28391059a04ca1c2c34b1d9a125429682db07de1a1415a848d0efe138c35a842b0d2e2efc5da8aef16720d0c2a9809707e20e121f7c14f1d9a12541f6887906ee10ac23c844d16e62b7c1a1864b012e416407c86b1010a0fbc371454d932205fc4db454b930205fc4d3452d86963b341c8c3ed07221a1415a885509c712340ae4391869621e42714133826607160e28390869705941a5852382ca25a228eca2f0d0a28da251c96906971a144bc40db8696128c06d88fc86eb092c1ba4125892a0e4c18481250431146648289470a3e23ba288c4e9167113e6310919a89eb11f438144e3a486125426ac5a50ea513265958681165112de1d78343092a193437187130e460e1e1d78425070e0c243339234896b058c4c940df8b86037a0d7c14f115222cc0d788a6894723e41c788fa893320c445842a98252059c462417d82fa0aa4514448d91321e62173c2ad20f615d417385bd2442176c84985f50a821ff2235c48d011e15dc24f904308da11aa15ec2bd05722bb223ccb6908562e12226cb6708562de2095c82702550a0e7f2887c84130e9c2bb8283041110661c989da882f05944bd43f5857610621f4c4a50b110f9694383e487cf0ae433043bd88460ef21bdc49f08f100762e4801c8697217c0bb421781fe085a1a3c61f0b150bee267879285eb018c56b42f3821a0052094c2070251035610380d480630434018402f869600ba07fc10d01fd0b5614f885685970ab490042ab83523ae2154c17d10fd0a8e2128970830f157c0c3421d853a05fc10e42318ab62ffa10ec24b23f9070e1d385a104e6187422b41af857e41640ff920e82c705fc4dc41338b4211248b7846508b61e1c2a191850ba504ae526839314b102062d08cc1010213f43c340df93020e9c23c9280819305fc4be40a990a22ab2052c2ab0c0e197c22e865d0c8633c41bd40818b42175a016c49b1119005e32882cd01520aa4047801724f61e7a00bc2a9037a023c040841703b620540168016813f1d444a6409d91ae1a14463409192ae19fc48f4015840e04a400a813905e5022607f8687115902060e1809f068e0224040402d814600b2036c77f1409015602a80b7248d01a615d85aa80ab491c0d780bd09a90056103812900aa04e400a856501220e7c01882a2802b01541038129002a081c094805502720b2c118883301fe0f8202ac0550c22081c09482d5040e04a40b480a500aa184430682cb096a0f843ba851101fe037c3388cd702660be4308851121c2009c04e84b50eea183487980690a4603241f3806d043a44d2034d0f3004e1824843924680ab081c09482cb014a05a402a803300d2159407f82a30556181c32f83f508b615b40b1802d025501a60b480a500d108c6018877880d300cc16580ff07c21de415583f5046219c48708cd7026601a428487eb20ba1eca02ac2070252015427782d582d21594177405589de05a405282cb096a0f842968775046219c48708cd70266009c87980a504620b2c8dc827900aa148c16a927524f10bbe313860085471f8c493868512c10a1e43686850cfe304a10bc47d116107d692c81f505ea0bbc10b40df891a0bec06f87eb238e0fa20c6c3251f7d054631c822a811b02f405b808d229104ae3f5812b031a08b2046c08d017a0a8a034c287112501563f591bf050e01a200ac0a5059605440de82a9002a023c64d8054882f06f4154919c854700ec1b6422984521202094c0d500c6059c31882a3089a04a44438417092f19dc45f441787da105c4b0412982521e8446c8887102d113637b8630854703543188167093203fc1d384970dee0fb421680f30d4609fc12e82a3089a183494891cd0b3e425438c85d8889b041425a8253089a3a2224cc6f70946098221dc43b1a6d125e15186a30502449a21fc09712890f862b385f885a3231c46a868311ad080624b86870f1904a645f83e11175035606a816d0252080406a82d10dee10de37e8a0485a34a14135c0ff116d04a6031816701aa080421b816d0252126409486f7087d04a613582d1096e0d2c094895309e2250225bc28901fe24e221bc16701aa080421b816d06960b4409488b6886f03540b68436887f1a04378443782ce018c06a820104d610dc24c8681087e2b0224cc2a3184a)) (q (ReplayFast.packedGroup 6 0x25cc4ce873313d901b60a681fb04fe09d41a383df243e201a023c165008e1a1403682910b1a02041a589791346264428f89f281031a1425189a313e6194c4f3406d808e1a142e88165001a29dc5898685001a1674603404782ca00344e182910b1a011c1a58969132e26fc28f8980808f00340b289c3052216344b489bf137a00663298996801b011c006801900da0b143518185011201b40b4816d008e0064040867b092a160407fc97b13fe1bec45f4089801a01b416286a3008e00640c2801900da05b4023816301034854130406d808e01b4343885880db011c00c8082808f011c00682cd01021a0403686a3011248544db408980da003416686a302da05a40238019039d01b60408687008e003400c806d01fe02043438047001a02244d340ff81021a1c023800d003203fc036c06d07c20bcc26440ff81021a1c006801902ca03fc10188730fb6125426a896881ff1a1c3ed8681092a0fb410085e518be0e5c25d873b1fca3a92040c00d008e0b3400c80810d4626d2044c2cd0bc621ec66b84750a1e183a040c047001a0b3400c89b50192271c8da84ef0c22116c07f89fb0cde22ec21282b10c2a05943a8897680db080c0444047801a006402386870d0206bc0e2816900da485410190e301fe12642c8808080db05a445e89f312f203c421683ed00da0aec3598695024a27620e2c8ad0192080c07f41af82da00340b280470d0e0064064887512d2080c4de847d0709011e103800d003227c402388bb085a03fc10180c9141e05a423f897701e20aec10c839313ad011e006801902ca05b44bb89f1092a03244e38203038a0ad42a780470c2a11f41a1877f01f24a0c35a82190b1a1a5c8a741858b4626d20b3c0e5117e27fc25a80d31139058e50888bb089e27ea094c6190d0219ec5b2400d82c6059c00681af025200640c29215039f26d44558967135e09b44d6418582c606bc09480190c5d058e00681af003208240b18185242a25944cd872b115106164d086811345058e104800d035e058c153818501fe03cc14490510aaa036c0e78962830b036c4524163835e082400c81630d0206120b1c12902c508260b4800c835f05b4006418581b625e20b1c9a1136a036c4bb40df82fe06dc32582b903fe092c35d86590d89003606f818502c61a1c33d8129115a265c4e589a7085a03fc1448981137e060c4b490e1001a18544e080f30572198c355874c82c7061400c81630cfe04a44d08a11136a22ec159829704ae019424986e912ee1b44870861514a906160d7801906b206120f4c687134227c44bb86530a9e0a2428f898e835f037c00c81af091e09dc3c5860523d20164224807304ea42ac8168465221907164bb8553136906be0c280df003205943438495134227c44fd8977084a13d42a784ef09d226d20c2c99702c6037c00c89bf02ca25a427881830a9e0a244c041638032271a095c9bf0d7240bc24040df8032032206dc24b01810326335872080570a941d39127011e15dc1b381c11fde176c16c82d70411006600c816d002a00640b6802b250a05a407f80c910420ecc45f88a51152144c45940c9803200ac94280ff02d205b406480db0702091c45f857f1149020607f8495010212ea06dc01902da00ac0b480c9250a03fc1f688bf114a22ac45488a70bfe19340c2814f06e903261f68105250a03fc90a82a705f6117c0cd921701920aec07c923301b500ae00c816d0056037c24f812a81bf00ac00c816d01be0e9c095c0ff0099037e01580df01fe0dec03c8eb9025619dc4f9839313b104ae20c89f481bf0064015816d009902964bd867712f1021e04380a48193230c28b82a902fe2302060c2bf07b1020639d8fe50efe2292015c01902da020401587f702d2127c12380ff115622cc45488a503fe025c0ca83f481030b240b681690386020407f8ecd071622bc45285ff0856211a015c01905f605b41f6819b005605a41bd81050182037c07880c92466018a064c0f11cc20324095815d8d661b543d340df92ce037c27940c1917a192c0604081838a0202095c0c92462037e0bf8962818322ac0d788a4805703fc01588ab053a229a052c5d70bb6166411f4079896a19dc2a6404d892e22f2015c0ff116222f445588a708d222a200cc15d0056184485490e301fe0fb4026867f137a22b44e0825f014a49444dd82ed137e448c00c84b6809b057401586112152438c07f812b092a27fc45f89e9084a276c1cc84bb0e763f943bf84168057037c33f815d025600ac94380ff117e057401580df0256112411386150cfe26e42a984168057037c33f815d025600ac2c080e5137227fc45f825701a603fc24882890ae6264c32d816306f607a2015c12b02ba037c33f8495137227fc3f2847b084a0ebc10b838b074e12ec4fa89db13d21cec39e874106860bb418487110e2a1c2c38d870906aa0d5c1c187f3081e0fe41e483c7068213dc2a4802b0a3601e402680c10bda1a2210bc9b9042e0b744fa837b096a106475c42dd93fe0ebc212849513d2276c23d839905da12ec39e871b07920f1c107820d1d723b4c7b781491f3d037e16e815d01be4a1c07f88ac85bb037c0ae9287092a26f44dd847d08560e640b284bb0e5a25a206fc15d05ba0a2406f89a685bb16943ed812b092a26f44e089cb13760e6425d873b0e221c541c389be842f) (ReplayFast.packedGroup 6 0x2c6054129801627ba093c00b170d0496005899e81ff002c57e40fd80162b9a06fc00b1411035600589428193002c5a540a580162f5a04ece471cb20c747274099837a481c7fe40918912132a046c4fd21c9022e5248675148d02265ce86751735020e0ca80f91cd101e603c8081859a435a03cc78122d501a613a8dae80c7002c506405b893a0ebc213830907f5014e2b9876f0f9211cc7f7404d842a0ef4026817906623ea2026c33d24b9011e11787b880671a0c33c8a7e8063156c2ac8a8e805f023c174402d81a627fa00bc08f037a0a940ed856b03aa205400b82c901d619bc4178db508b6119c002836d016a1bd200cc14f04510036124800c802b188c8224013852216640a684af0a860f3c350400d852e470a001c0b10005002e018800d005e004c01680190066011c0b4801502520a9c90a800b0512124490b905105b2197c02982c50102018c31c86131bc6458429b81991a2a013404b805b1461011e009800d003200cc0168031005e0974094864f054e48542bc800b051212440f192170c4a197c3c8863b00f2403c2988537058a05a420e8761203e0a4c0f78047017a013402a84b900d219ec26e891480d31f34488806909c901561458f4c809b2d4433d8b4c808f0c0c0fa8b370cf62cea016c02f0062004c023921500320034019802d00a60a9c16c82c502d2124432f8207051215e40c590510016020431c80551bc645840268d1481031894323900f0a52409c85e808c805b011c00982a7001a006401984910cbe18f431d81690016189410382890af2062c90a8031005e01e4298802d00a6081c07280ff0cf6120c4fd80d3117501e6018802f107a014e41f867b2491013610381670cf6268411c8976808f00c4017826080630034009816d00660054017928509660034009816d00660e9c00a837b093e4a1401780791d7212e4026825903fe05a405280ef0f7a0aec35984150daa049c11e806f0356064c81381fd0c7e44d2006c02f001a1cd40178013001a05b40239285006222da023c00d086e00be009800d0a2a00bc023805302d2080c144899d06be25ca029c00d002614541be8047802600bc1648515001a057c17d83a702d2070c3518087093e18740a590c10b1a011c54280631466147c5a44047933a281414f8a0513161a3c64880de805f00640098515001a09aa00cc16d00270064009802f0d0e020a017c02f008e0064009917509ce0a442c681e88033004c42d8053008e00bc009800d22ea03545948b2109ce28bc148858d22ea018c00c8183163e0a24541405380a6004c42d4053808e00bc27381fb04ea016402988ad12d21cac4e04053808e07ec13a8623005e0a44222806d00a604f429287c080a7011c017844500da03b42739175002621ac2a78053132d01b60fd827f068e09d4311829103961ed4301865e80a725a409589c6808f0034009845500d900be0648013808e004c017867f011208d4029808100660b7c4dc4053802602241cf8235005e19fc0238081056e00cc222820713fe27a425a89db10820bb40294081808e00bc33f800d140d00be009800d0102022411a802f13860b7c4d34081802600340448235005e004c044839f046a01b415b8981088a081c0408db5220e1d8c0c48421000a26ec8c481f4810326f42a589c1137610c41768080805f00cc01740819daa351476b923c80a73aec0c88f368027011c00680d5011619fc4dc808b0cfe003406a8053002600cc24f804705de0adc3b791110101022e4cb800d01aa269c0098047057a003406a80530066127c17782b720aa1dbc14a85e92222020432681ff0fb622b44e0898102660934219876c8103098c0b34013808e004c33f89a5001a0354029809902ca004c023808b03a21744040408b888a0242040c08b05c21ba47f280808133004c33f8047001a03543d481650132018c51c82e105061ba204cc047002619fc4d28047002619fc4c98047002619fc0b28255073a1ba47f288848027014c222800d01aa022400980918b7a15d42d392210bf6117422d82cb0382006c138854101fa174a009c047001a03540b2809100c62cb45178a8300262c82048c99702ca260402382bd053a06dc12589cb077e25a2044c04705dd020682c828680a7003406a8053074e011c1bd849f0f6200345928a93170a05fc2708eb880a7003402387b1008e00345cf8ae516f202040298a4281030034023803102ca0242023c047001a45d422f808880db00344e14047801a011c040815f00da09aa017c91f005e2de2040c047001a035404c80630546020424d80330522127c2c6809d0d0a1464544825102c502763f4890916422c8c034839316390266023800d01aa026401984e7052207ec24f858d055e1fa40928685013a126c28c8257030a058c3958b0a830b1cac55c4163903e0e7204ec685001a0354019849f013a28645158257079904960928163030a147c47a872b15c5061646f872b1521058e48d872b1705049692588c7143a292450a8a41036e10cc16a4099801a02264e186851409011e00680d5008e022403689b08113003406a804700c60a8c04082bf052216340448685169e025c82c86530d6a2d14360834b20fe2a22044c2910b1a018c59080970032416458f86b506961b041f38a8281032c943428b58808f003406a8165008e01b44e187830132)))) (q (q (q (ReplayFast.packedGroup 6 0x5a40b582d6831b06340124295852a0c0a174c2b71b9e0d346e840d781ae0092161c1f500490a761768024852f100422883fe84a30ec486242438c461f9c20d41df89521e6a09fc48b0c9e059c02681f5097e0c3c26d84d9027d059e17e8d450539014e32b830b02de014a09fd035001e00443d140538cae0c2c091813f02e2098c1d482e702d6041402985d70ae60f940bb80e505e504fe32b830b0752014c66f865706160ea42458053027e197c31c85d8827f195c18583a900a6176432b830b0c66150413a805304f232b40cd83a905ce05ac08284ea813b094404e405380a601ea005c1af0016052a029c13f00a6122c0ef856d02ce0a5c2b9816f02ee131c25682e702460f9487b82fd01ca0af416180ed04850b0e174876b1c2d0af60289084852f048c0b3813f02de0f9402982e721ee063412180e503be44f48ad8e391c4606c468f41df80a6059c2ed40538b92077c31d813f0916059c1f284c700a60b9c09184ad02de03940bb81b5820a0bca09fc13f0b9218e40ef413f82ce0b9c87b8025088e06d43b781df1a8a112c0b382e701ae05ac09f844b088e06d43b781df1a8a059c09180e502ee0b9c3c28251052e2172128c2511ca60c6472542518646094214bc0f3057909461978e44836b059c2fd86030c7a44f409187fb05e2184a0b3c3a900f503b60da83c306e101960ef807a804b059c012816f115d00960b3806513b609444ec802513760d3c4b5812313520034274899922ea274a032c16706aa0d3c4b582c3021a09444ec8167024626a414b825700ca124c37489d31fca0b9c29c8441239202f407280ed02ad09460b3825106ab05c44dd425184a219e44ed42518d06275c32b8ff1069e25ac0b3816f115e12ac12889d307421104311845d0fce1ed2128c25109250d3e0b5816686971f843da42f786860fa214ec60303bd09be18082f705fd09a62da82598b8e17147af41b5860e0dc418d83271e7105860868173040e06dc09282c501de06e40dd826f04d206d412c816302fe0a7403d822902c21b1c10e821106961b6435b8547216e085428a806282c33f9436891e3012a058425281288697033c06881ff04b203bc3eb823d0a42065c26643479d7e1964761434185360a840c4426783fa073c064826705e901a60de80b5017617ac03481f2810f335c043430b80f608a216bc07b050d0b5615d814f0dba06d48f340fba1d603ea122c7bb21d5063612282d5031a0b5c6c642bd857a0cbc1918e8e85f7122c03d41c5838a156c4da42ef85de0f6a179c81d1036385c08c8e32826704cc4d342ef80fa01147f442e985d2391472983331ca10ba61748e5b0636392a174c327063a3922143c287045103d614f85f101a603d2173c4a90882135a16fc67d15010b7633a8b8085b33a1c6b881171f090b5e16a83231b3d0b56122818d06720c846c7418d867a0cec0c64245848a1fd419f83291f6d0b2e8e98042857f093c12589088483249448485f1123904fe028908681af090429f813f01ad0af674f8e9b06323a4a15bcf751f120d3c6ea42b588064912157c0f301de296a132c03314f9090629f824106620c646c742419b060c947cc42278c3643dc0214209856203f415f81ee82ab0a340aa41e38ac212020edc30f224614bc021412b936a034c4fd40a583b601ec0b280a50b66438430a8227025606ac0b4877503c6082412882b101e60c24217849d08021ca437986db0482099416942278d0605a40bc41db82d201ec2d98810830b06144708d62830b0d9419a83291e65056690981591e860cfc7a2415986520cac7ab40a582d601ec052868302d2076a07bcd450fb1032e1d48a9680b700644b1816b030900660c2801902de229a00cc019055e260200cc019131e016c33e899280b700644c78185056a262c8ba897d001a25fc091868313210036077800d01ee056200cc019055e26040c28441088e262c4c18989130e03c402d926c80330abc4c081850032262424383a1131603c493683a90d661a9c36a89930196048c113897f0c2a1cda00cc10d00320abc4c081850742122c4c8864b0cf2264c3d283fd12fa25fc077815880330abc4c088a7030a262c25080f1075e10a41d480191326032c091897f04ae034c29940cb8cf2264200cc1850ed2032c204897d130a261c00c8990856b263c0c282bb24da3f9437486831322048c032897e80b730b402d42af82e20612118c2310876048408f8d1c846334bc744811d1c3102a605482af0aba08c2157c89717f90aa64c2855b13cd0a9e4c7889b13c90a8e11a809704a90a5628085070bb50a4e047836f080e4a5a143c1790cf2018a141c68302f109f6269808684ef023c2bb83a706dd09c632a830e8017002c8fc426d801609f2066c00b019901ee005807a82ef002c0bb426b801629ca130c00b2435095600588d2847f002c47542398016289a11ac00b120108a60058a0a8433002c536421780162c1a10ac00b140108260058c22840f002c4ba4201801629720fec00b146907be0058a4483d3002c49041e380162e8a0edc00b16dd07460058a86839f002c5a041cb8016243a0e2c00b16b907060058950835f002c45c41ab8016256a0ccc00b142d06460058aae8313002c54a4185801626320bcc00b1389059e00589d482c7002c3e8415f8016278a0a5c00b136504f600589f88257) (ReplayFast.packedGroup 6 0x51c0e541d1829234fc11b8eb70c7e3acc0d58eb9029a3ad4833890d1c46044473041c5817a3ae20d5c149017a34fa0a4c2371d6e062475a90671c46052408d863f1d65052631c81490472090c75c82371d6e062475a817706c601ec1a381aa8293090c75c82371d6e062475a8eaf04ae0d8c0ec8ebf20ce052411c86391d66388c761822b041a074403d83a70389095e11b8eb703123ad48338e2302923acc11c9049061a0f5c1e88f031d8608340a542398472090e11b819f1d6d08fe00283028473131475c4237a172398431f86331d6608dc76240e9894a076c1d780f90046173c64940a79cd239fc0f28dde8113029c044867d01d1029e61480a7173d08c63fc9032845b365c1a88d12818f192432380c70bb108960098d7284430a943518281224e05c412e87f7058e04e40318129024a165c0af82070252049413682f684330c1c06b42178542016a0a9c0f902a60b82063c5df018d082601d826e80af121c02b4201833606147d241fd855648f40cc83ea83f720f4424813100263ce2012c335004907d619b802483df0ccc01241eb872a00920f4c3310049078e197802483bb0cec01241db884e00920e7c329004906961938024833f0c94012419b864600920ccc3210049062618f8024830b0c740124159863600920a6c319004904d619f802482670cf401241318672009207ac4a501e9032e09a82bc805f032c0c4402b805e00aa093c133115903de76b80f6824700340ed40ff817a000a046c5c9011903f6280906a81f7048c03d40f5858207aa076c8db11e6114c47a40e9814e309206ec0dd1625038628081e081930044070409385da4752036c025030a41240ac40159406003600691750e3e11042578015098e01b42e69025017101b600684af0882005426387e922ea1c7c07486230c8e3b24036813107420e9481280ed02ed01b607487e9001a11043118641002a45d438f806d0742024a00ac00d0e3e1104257862308ba0d2a009c32d004900368ba830b01fa00343f4813f088a03a4311814d093e004c14881fb002a190413a828101f617d42b885cb231a0132006c00d09ce049c12a80e903fa095c07e813f09ce03a40fe81ff0fd2127c10c820101ea0092006c127053603a400682f5046a03fc12b84a50fd2085c0ff905b0be2482a006c4e701fa049c07484af0c4604fc24f8177019200340e7826703230e3401240c9801a0322093c51502f103f607e8445201e188c09f814d0026191c32080fb231644d207ec0e90a2a098c09f80e9095e188c0a6819b052207ec2cc827f0c26150c00d83b70bce18e412140e9895e145489b81a503ea091c12f8221029a45bc3f484e707fa0c2c14881fb0c7e16342cc82750502006c0748341032207a40f780fd024e062407781e2832308240c840e9a24e03a40ee419185a61ba47f286bf0322066425882388323064411a819f01fd064682c84b1032108860d2813e843f058416c41f583f609d413f8291034a44dc31181f50c8604fc0a6866883eb1494926801b0b3204fa0d2c62308820694110871f0a4a0ff48ba90cc834b1104257809103f60a0413a827f08820ff48ba871f024612bc0fa822d044a182c31d90e510023f8489a81a5054e171405e8848834b3be47af81a51d7d03b601282fd01da14bc81990eb00d6055a0fac1fb04ea09fc22083fd0e3e188c0fa91af0e2e191a0fac21f0c8214948234155886a009209fc01701bd045e08b823f046102760888d2c80b3027405e805880ff118c0fb405980f6027426282ad00b201fc03d809d074a05bc0bb812301ca20b203fc2fb055a197c03d809d097e0bec03d809d055a0e9409f864f02aa07d423b900d0ad201fc1a481d5000e1fb20fac09d017649ea09fc09d00f60c241d2816f02ee11c4012878b0246059c31d8ec9027e07d42088156861301ec262809c860b16fc797411784621f7408981171a4105860b0812110890a0e40c82830226047469a417d82fa03c406c429f82e201ea141ce571c3a045c693404d809a009204ec07b024605bc04e81b582e2098a04ec07b02461e2c0b780e5051205dc17d82ad201a0b9c8a29221227a027431c816b0369027604e926f06d20c148c6816b000e00148a580be813b027485990f9248d027608680e5013a0092125c39b0049027604e804902560e6c3c2423f8222046408a8d28840b0d4475441d7805a26e20b0cd95023234d2000c0010816101c1ad903c819b14f401240c18656009200bc01705060c2a00bc07b0452005c1a64099885e009200bc2c9014a1bdc28a816d0032072c0bb809904d604148608017047e49f491340998b6605b4052801904aa072c28a826b020a026411f855b02fe484204cc16d049614540e0807b0132030411a40198032052a011c309004900662d9816d0a2a0b2432880a500f60d3c314826b020a0584848819d177632a4008800500320a940de8017203220bc05d802323c2075c6da80d68047008c10290e48033029493e80cd1cc205fc00c40cd819a39820b0c5b3014a0d3c03d8099040e0a7c130864b057607fc02d855b02c20ee204cc313002e02bc04c434f82da145416480a504d60414860923302490d36031807b0cea08a204cc1bd058a0a948048099038e32b2179cd6f1d0a043c71f42d782d6029406f856505ad0bb6004801100ed01c6038802485af)) (q (ReplayFast.packedGroup 6 0x33c06881a501823682068cd91026a3f02067cda51fb6073c7e24087810e3e22057c0a51b4236140f78da4814b02947d581351f5d02960fa80251fb502864f28c0f0abe2ac204fc09f1b2236840ac8d84813f027c7d581cf1f35027e01281891f81025e0f481dd1f55021e6bb81e91ee902160428f9d033e361a042c1e9035501ee15b820505d101a66bc8f8b033e3e02031c4d105f20d22024c1eb04962dd2018c2a700b61574154402b939200c454b855b030e2792005c10d01ca01246a2818f05fa133c034800b00561b4c095402b8496488c015810f018217047e78fb9206e3a82005c06905fa142c0c78ed71a8a143c8248049021a0394031802b00f61b4c095824b1fa6043400584c10cb63ae47eb820f0cb226da03dcdd91fb60d447e64069821a002c26282fd099e0bfc002818f206601b2031c22d1b4900ae08e8025026a077472390491cb10076026911303f500660a48f371e9a07a46b14017803a081c094807b002e016c00c813f050e40fc0068125042a025c07c802b02be0d0c011826d010900ae2ab8086803b04a403d8019050e19c4870800d014a05942c68615042a06bc24e80f30046026404f812902be0d0c011826d0705005e1858019002e195c0068286802f00741038261002e037c325801902f208540158063029607fc124913f02061854139812480c7007400c8173002e037c015801d040e085407c84a105b604f43bf86b30d2a0ebc0ed83fb004604a2015c65700320a1a00ec01905ae049432b82870ce24384006858d0c2a08540b281af01e604b200cc01d024a006409c814a803304a400e812505ae081c25281ff003a049416b820705760984162807b0452006410b805b0c96058c09f816d035e0934077810720b60b5430a86b10d661b1c139868d0daa018c0dd81b9047a185c12681ff02fe08740cb8211014203440678692803b00740a581ff0032016c15c807b0452192c0b48261040e4834358810a803b1a8c0b4820704c2006402d81b7057201ec11482170c960b24031816d035e42dc35886b50d1a1b0409480970b2e07b410540198032088409f401982da06bc0b4814b0032049400e8063040e03ac0ae90b6803b0064092814b001a05a410a80db040d00660b681af00f608a400e8063207e006406f401d85ae081c15d816d035e03ac0a5824d03fe0a9425390b7020e1ad435986970daa08f40c98313027e199c04a802b00d204a4057815f01623ff43af8343003a36d410c8388829f3e1c7b781851ef5042e82c812881d703bc10340e982e206ba06ac6650105027e393829680f3020c04f80790ac5027e0b880de810722fc08580d502ee0e9404180810c2a05dc3b482030956122400686a70796108c0748171013e247c46387551239027e341809e81d323544a987551295027e46b82b1013e2552041c08302ee12241d286a7084612ac1e58171001a041409180eb1002053c0a988ff01d203e40118e6e82a7416435a86c1012e0f9c0ca414f8576250447288fb123612840a940e9834e025c0ca814f123e03a448e414fa0b21adc04b814f075a07241198c7a834f23fc47e8023034d065647480e911cd03ae0bb8123010612ac0b883a5001a231c46088d11186233414c81b70046230c1598801032a0b84789875903cd020e2558177074a0f2c0b8800d020a0a242b7808f052615ac2be80eb0086435c13a828103aa101c09190ab0d3614c406b80b105a2160c041843f1205020e0e0808312090706041868311e9020e04b80831281035608588bf038608d412a800d03820354082826b0546377c8b08082838705dc0e1813e810f09dc3e284f9074e021c6da410b917e05ac0bb80a5859e029406f810b09f20e9c13e41538532054a106cd6303123cda0dac1cf02b235720c5c67d123503b613a90ba819b19f447a407980f603ec0da829f02ee15e407d82890316014c1068237043601e412780cd01da06547134237936a114c476421b82ee15e407d82890316000c33e88f102fe2452106c8df121205fc00141d181de25c20e3c253057d071670881ef1c0906ae6c9814d1b35069e1d783e2829305240ee80131ab905266b080251e69051e02c81c6817302e46b081cf1e8102e60cc81dd1abd000e05c8eb3029234fc0018ebb034e3a8c0e781aa8173052469f80031d7604d475e86350006071473086ff1d8a052469f8ebb026a3af40128eb50a02051c75b852903ba3ae405c91990c761ce47608ebf1d8609c4029851b0a9213dc32c85dd0cce227c08441478292051c69f41c5838a3af40a48d3f00063aec0e78e651d6d07160a48d3f000604d475d414980063aec0a48eb7033207120e5c4a9207905260e280031d7604c43a58ebc828f000c0e78eba8007000c75e8149041a3ad40a38eb9033604cc75b8d3f0892111420f41478292000c75e81471d6e03040e841479912083475a81cb06b60d8410d84032166000c89a8147029108360a480031d7a07d40e841cb8292072c0e8c1471a7d072e0a480031d7a03040fa8eb71d6a072c222859a839711240a4c149000644d40018ebd029234fc06081aba1223ada0a4c0031d7a02f475c81e303363ad48818eb6800708dc75b81491a7e072c0d58eb9029a3ad407e843d0005072e0a48d3f017a18fc0a48d3f046e3adc75c814d1d6a422c76190671c460744759822b041a) (ReplayFast.packedGroup 6 0x412417e82ff0b0a133c00290330062033a006c1c3016a06f401f802f017607540b9800d0a160f4c1808007000a413401083dd0aa217843288285051e06d42d6400d82e605bc03c808b03aa00fc2058043005e02ec046800d2002086a046c1d900b648f404c8a02807f022c0178173007e005c0b4403f805e05cc01f81230b5900fe0b9802f02de07540db90e921224354021816b017603b401f8ffd0062005c0574043805e07540b98073215640ac16680810086432c2c3809b05f605ec13c808b02d243540c0404383aa05cc0178073215640ac1668059011a4394283804300c7022c0b44043a12205b2017c0bd011600bc06a80bd0116010c01781d500c6090c0ea802f0086022c05e806300d701ac0e7818680d7357c0d28d6480c740cc007800506020bfc031806a8087022c0b981d500e61364267802f02d602ec07390910a6a06f405e81c300860b0c06782fd0602102c1068007000a07641a4802102160224050802307d6016a085c64f07ba196a073c0bd02e600bc0b7807903aa136426780bb037a06dc06a82fd03c20c04003800506920084085821b01ce0f72085c05102ad03d658c8679162d00be0b9802f0a4e14ac05e816f016a010c03c81f700e222046b4402f805e19c40218633001a05cc0b78079020a00540798047813239ea017c1730176011c2a28843005e022c0db815d048e042a017c16b03aa05cc4f2838b036e291c5c48ba915d203d4017409f95d22c6457f8a29162217cc5844047808e05cc0ea80bb019a1514280884309fe019404580bd0062027a035c1e7027e32ec65c8d651eae073c0358f44827f079c175813f1876358c61c81a51abe01ae819845900d607ec209908e827f079c09a80c1196a32dc09f8f4303f6104c118425584aa1a0c33e8c1284ab272433a8b8c84a7439c2ec412d825a0522100c20104a6078c0a68fc884a73e740cd8fb084a33cd479c819b1e6508f611e8e58849f066c749424d9a6a34c40f18d3881bf36a406f8d8684933d040c28f3484033f5c1008fbc84873d5c6b180c11e85035606a8f391eae00946b2423d9c9e0614723423781320a2c11b404f809e060c22c404fa0920bf40c782ff099e013c0c642378132008c7da4165847a0592116c237045905e60b8836d08ce07220a8c15102f205441218d81029a3632121c151033e07a47cb423d848604c411e4243848606640098f988487090c7d0417f849205fa101c1fb0405092634182dc848705647db423d82ca06940f78f94847307ec11c422583f608f20afc15f048607a411242439ada07747b8423d82e2072211cc1e704a108de11b819900263cca11bcf4102b23cd211ac235046e3f440d28fba846f04c40cd8fc2846b3f747e381991fa9057627f80270c89054e0a985b702b908ce6fe81ef1bed08b67a18f4d029a3cda0b2c1651f3e3e5c0cd8fa882cb05947da81851f9905960a681e31f7d005e0b280168123024400b413d827a005a104c209002d08a61f9801680af015c00b41cb8396005a113c80b002d08863678016843b09bc00b421b85de005a0efc1df002d059e0b380168433089c00b41238246005a10bc2cb002d020604080168087010c00b421586e6005a108c6a7002d083e86b8016841b0fdc00b42078746005a03ec07d002d08165fb8016805300a400b42038d3a005a0ffc443002d07ee254801683f310f400b41ed888e005a0f5c441002d079e243801682df05bc00b41db8956005a0eac3a5002d072626380168387130c00b41c18982005a0dec4bf002d05c62448016828f112c00b4049809227940c88b88819b01cc8cb4079819a01e206ac0d51e6e07d46b140d5826a07bc6ae4073828e01ca066c0d5002e05c400b8177074a22fc06680170b66062c33e82e712361d2448f81eb00463d020ddc4bd002d062e2b18082830719cc00b40478a52011a0b5c171002d033600b88bf02e205ac066818b02ee16cc33e88c70306158c14488de819b005c0b880cc837306e40dd8d9d03c636aa0ddc1f503d23f620dccfb31b1204cc7d341b782d6005a0dac1f303f2400417841af9d223a5c0c28e9e835b392c74981131f5106ae3b290628117131400b40338066022a0a5c14b035606d479941a1800606843db41ab829606d40128d5e834306840d68d4a834f05cc2ec41978172358c0cf8f42832b35847a68135017249fc7a74189816e0f020c3c1351e8905fe5bf867d17fd05e60ee8199002635f2063c7fb018d03d61a180f482e70ea400b416d837a1ebc0f94169817a0b0a09fcf3708b23d0a094c129027d05962928545222a009c09e416382c605947e2814d1fa505960f181851f71058e7d78f9b03363e8a0afcf6f1f0a00946b8414982923cd20aecf3b1e8e05647ac41539e923cf40ac8f5a82a305447cf8d7f039e3e520a8c151004a06247da41519b1605646ca413f827e3e8a0a5c20d1e8505266b081891e8104fe7dc81891b3104f60218081204904e68488d52825b04a42dc8f3d03d235a2094c129029a067c6c241299f3607a46c8412581de290a08ec1e107aa133c031800f2065042e4f8805b12ee0eb44d041079a56066c69241039d3e07a474940f99d323a740cf8d3681d718fc0a8403380660b7c132408b8116292a042c0851f7a366c0c48fa481bf078c0fa8d9a81b73f4c0f48da481a3078c0fa8d98819f))) (q (q (ReplayFast.packedGroup 6 0x2c40fb401d802e00340079105003a172405b81be803b1494006800f220a005c0ed846702e2000c8158dba802f003400780912209004e00781fb001a004c0018183001e05bc006803b003a0c0c06184cf002d00761d880c4802f43ac114401381220822007c00d0006004c05f8041004e003c181909f099e063418781fb0121003e00b801d003e00ac93f80250006003400980bf216a175c2c691e9001e08440db816f020a00d445f86790b52235a01ac09901e603e2012c0250057007c00e800d0006004c05f90b523d2003c108801702de063484890f70e9209a42ea8079013237ec07a4027809e42240c6401f803a00340018013017e42d400b816b02de007c03c8099004a063484890f70e9237ec1348ae8804b007400685010006004c0b78079013202fc05685450a56409a00fc00d0006004c05f90b502d6007400b816f0bb649fc4df88ad004602640388d8c803b005c00e927f003d008606e8ae4803f000c0cb8194803b000c0068013017e003c1088017216a06dc0c6804f21ee1d2404782690baa036402d8b11180a147c53a4013801a000c009804f044a11ba00cc19d0341004e00180b90026358a00bc0030305004e00b801300ce435481c81a6802f000c7a1819f1e99004e0b7807100f1003e0f381711dad0036006801d001e000c00c80b10e96005a006c01d0026007c2948021045e0032010c01d0e96007e009800f000605440588e0b02b23812009c01d001e000c00981dd003e05447148d18803f0664009801d001e02c43a58e02803b003c001804d003a007c00981310162382200fc01d0006013400780b103890076001804d001e0eac001804d001e02c470981e31c0d003e007801980060062006c00d000605bc03c804d02a214a405f801d003e087c31a863b03be404c10291ce803f14a4935818300790076006800302de01e402681511cca0a0a007c16f001e064c001801f02ca018400e401f80061d2c116400f812a0034001801f004200940b78079004e004c09881991e1e3c24030908d030600ac7178113001e39b2015c0370282417477e81191cd9009e0068003004a05bc03c8f0b03de056478c8f1300c242340c180271c6200dc0a0905d1dfe04647384027800601e40898e71001f06dc0074025804e3c2c0128d50804f004c0ee8d4e8043000c010909102a10086010813100260034001816f00f204ec6ed8165035a14dc7744021800600846ed909102c900860068003009a054405f90b302de00840c1807902be058408f8121007a349a00fc003003e1f1c00f802703c600ac8488f1a8057007c01381e90e9604e2013c01f21223c32010d0f10c6a077a00fc0030459005e7038e0d029a383a007c2ed02010036001800d016e005c116400d803e05bc0bb800f00060544006927e803f000c0bc8203000602dc0a8927f001d005e001800f02f2005c05f816f02ee0034846401782de05dc007800301620544006836a801f000c0b2804d00c2094a006c0170006003400f80210c6a003a010c0030041007e29482470c8a0c5c3a58247021a007c08b40218e96057a00fd1cf2065005e001862d001f39940ef400d8006060c93f400383aa000c04581bd001a003c171903924fe01f431687f8801f00340b9816f00f206dc05e808b03aa052c07090890ec2055a006c0bd011600340358242801b05bc05e81bd0116000c0f381d52122003487b805d21ce0ec4007800500ae413406484770446074a006c1bd0116000c0f3800d03aa05cc0138011006a01cc819830f001e08e41d891770c9e11da008c021004e007a001c01102e6005c00881d502e603340ea800305fa0034015808b02a500ae008800302e638b2008c08b002100860138f5e80230084848803f0022075400182fd017605cc7af8dc91e7200ac06a8ef71eae0d4c29780b302de08cc7b0824500f207940aa8af2807f075400182fd02e601cc031802ba1d6022c06a40218006075417e80628023075400182fd001a05cc010855500e600440ea817321ca01648574021804202f404580ae80431704006401f8b763d9a001c00d02e6007c8008021004e133c00180118b763d9c18a8f3d03ea06146b490eb1e91000e0068173003e40040108027002207540018fdf0a0a00aa017c2ed234d00ae04586408007133c2768f651ebe146c33383150a12141479c80031ec605d42ee802b0b1e04241f68023061e3d12015cbe7053a3002013c5b70b823d82010c01f001a02ec0ea817309fa13fc4218065004202a40b5867d005500860b584fd00223dac27f806502e602ec42185030a02007c80084ed001a075412a817f00420a7479d40218042084c0018f671ed205d428d858f0bed0086548867d157500460ea80110042022c01740218022009c031401182e6133c875861b20660c5c008800502de038c0ab8078803f1344267817303b6008409e902d04ea00fc17d801e807f05cc01080bb03b640b41408275102a048c00681d50b0e022c01781528043070c0b99025007e028c0ea800f209a04f416686510042424487b81f3051a104a01fd0e70043022c0108173204a020401381688043076c32880bb03aa0bfc0038005209a0084873803f038611da01fc1d505fe00242698173077600fc202813c807f0754017c18f00d9003605d81d502e6010c01f840b03b2022c05e81c3001a) (ReplayFast.packedGroup 6 0x101c14a85d9008200ec05f81f10365003e003803703da101c00c906b0a0e003c94b80b7002a005e12c801e802b016c00a801707d5007e0268046803300dc045800703da101c0a3801901f600fc00f83030b5e133c11591cf033a06ca00fc045003e00aa00cc1ed028e039401b808b000e051c0db805f005601e2003c1b703da427c0028009000e419c20380eb01fa18cc31c808b006e05ac0f5805f00ea1c1403b80ab0102006403280010096171402185d703e20682021c033011201ac07880171c35006631981ed213e001c00280770156020401b808b20ce03f402f80750e0a01ec00c804300d2067c08d81151c3501a604e8d1e80871c141798069060a010a00cc1ed213e001407e8407003101ee29290a680ef07b407e808b213901d60f6909f028e03f4002840700f200662a0801880e7062c078803280e3348c0f18d2a80db078c0a68e9a80bf07ac0a3805103da427c02f406b8256019c2ad805a80cf26dc06989fc80c7093c0d7402b8056004202fc08b003d00ae0158705021e046c0cf8e8480af34e40cd8d348057004402b8705022234e40cd8d32802300ac0088e53033e3962008c02b002204cc727402786ba351200fc05f03da0c4401380410606019c85a840d003d009e0db816f0ec20414206802680bf018c02f4067836e05bc0824063826e06dc0f582bc806b00d411e405f8622035a02ec24d020607d40998e9080b3067c0608e9e80af35c46b7819b1ae9015602a814e809f43dc2ec40038006013c0a440138006004c128814d03c63d1202ac055029a078c7be40559ee6066c7b6404f809e05340f48d5e809f35740cf8f32809b000c2e08f4e80030004024cd67008e067c7a3404780063d42021c37913e100fe074818a80030004175803f015e022c01f800101a2036a01fd27f03d60032000c0011ebe00fc0218001009232f493f9039000a427c0e5835b030500fe8488043000200fc7d78f11008e49fc29482270a89011e28181a31db1010e0008049007e32f40218faf0a5239940018fa3012e07fc0238176808711640fd8043043a001c002903305ca133c17e83dd043501266858ce50a020512023cfa31d2a025c08a863f010d0006000803f9b0a003401bc1eb007d00060008036808704743454001826a14ec021800121660732000c1350266010c7e78cbd03f600040d88ee4808704cc045803f03f2101c0d88eb8807f07b401ed035061e133c11f4037826614ec052808b1f4500d601a819b03c6391201ace53029a392a015c1071a4d009e012808b017e0c0c8a384cf045e007a012c08b007603f48359147099e43ac00f40218606007e2ed813d001d004e00182491e9d0046060819b1a4d003e800800d0382004c05b800f0006140427f87ef025a04a40428659141d003e00980b702de01e480080030022035c2858065003e00840cf819b1b4e36946d48379001d008600180711ac1007e001801f00e2362a00fcd5f02663d12009d0010006004c1b782f90a02142c287829300ca00440b5800d03d6016c1f5801d8112005e01189f0802700340e0816b2002000c0f681eb0026076400b85010fde18fc00e812d01fe05fc001824b0352016a00ec1d902de01e40b5800313ca016c03d82ab04b6012200bc1d9000600444f2805b055606444f8401382de01e40db816b2002000c20585030a1a035c0b1801104020194058803913ca07dc04f86910322003e32c8c0e801b0034007801308161d3c05b801c8027003c001800d007605bc00980b701223fbc8a3850708ca007c03a876721f200840128017001e004c87c802703323d12013c0031091009600181a502623d02010c0171079007e0db809103b6007c006800f0076004c00b816f05da01dc097805f004206ac3234021801e004c87c8017001a00ec00182350bb201fc06c817d008d007e0068003001e02dc0488fef0a0e05bc00b8079018e000c048800f02de01e405b8fef040e003401d81db117e451c283846502d601d43b380170006003c0b7801321f2008433c891f003e246a010c00f002643e400b816f000625544a3801f804620f442481311e890076007801321f2000c0ec81fd00b5005e00780170a4a0034882801d000605c4108902b01fa400c0c4401d82e2000c2e481c9016e3fba00bc00d001e4414009817102de00ec3b380030422007400f802103ee005c588816b162a19f45724017801e05bc006803b0ece06dc00980170e0e007400f802103ee01e48468003013208dc51180f11cf50086058800e803f003c058800f02de007403c8003001a44140b882110026005c01d876701fa37ec04c82ed02d6022430891d4803b000c006800f220a05c410881b70026005c383908d02de00ec3b380fd02d602c40298457012636f430a8635003a37ec34880a70332007c08c8f24803f22fc00f86791236082c463401f91ae082c4a3401d801a003c001910502de00ec3b380b103ee014c0b581710422007445f848511e90076006800f00064414058805302d605c4108800f02de003401d876703ee004c846801d0132008200ec00300aa2c0a00bc00d001e03f48828003002e1194869801d003e17f41bf85d6803f003c00680fd220a005c23290d302de01e400e801f03b6004c846803b0ece000c0b580b10c0a022404c82371bf6095457f401f801a003c0b7803b0ece)) (q (ReplayFast.packedGroup 5 0x7c01580fb011607ac0f6812b009a387200ac5bb049243a47a9400f81be35fc693812702560f1433e802d16ad00060db800f03d643e4000814703d6003c0f68015228e05ac00f808b000618fc02e8219009500560f580052069003e0008043002e022c001863f01ae07b48a381b70116000c31f80d7008a00440f684070c7a18dc0f5814700a2003c00a825d01e6217200ac01500963504107400f801e006200bc00103da118400540158256019c34181268017000c31f80128003000c31b81ed00160094001863f008600040058017011618f40f5820102c606dc32c80cb14fa309407880348017000c31f80010116035c00581ed080e022c00186370c7e05ac00b8293002a0104010401580b607ac1f580150039002e0f6808b000618fc06b804901ee00c2000c1eb21f207ac02181ed001600f400085c50116000c31e863f004604cc06f86590116000c31f81eb02460c4400d805c804700042e2808b000618f431f81eb02460c4402e801b0cb23ec40f480de80373094078816b036e00ca005c043006e000c31b808b0c7e06e40f590b3028e07b4188903500ba473c003823b1aa1001e0878e5903ea391a001c08b001607ac023927f005e001c0a381ed00f2014c2b7801b00060bb487d91a701d6008c47784531225008e00d8147001619e4041401b805e07b4005814700f215bc023805303d649fc31c800702d6247c48d802300060bb487d91a701d609040938e54801707ac0a3800b028e011c0f5927f0c6618e4017800702d607b40db805504420dbc236834509fa00e407d8cf106fe006c292821724fe012c01f403981ca071c01c803b10ba03c44124055816e011c0f5927f000e000a023c1eb000e011c06b90b3248d011e003804700c2004a023c00703d640d40094043828e01e2017c04703d600bc8598043248d013607980ef14e9011e0f58046809701cc0444047a4fe00ba021c02f03d643e2017c007003e00bc045803f9cf239dc0a68e7480733a1c742814d1d0500be01786330116051c0bb800703da00fc02380f3000600e402191cf0285010e021804b022238d2025c23b1df900e600381eb0006051c0f6803921b603ac42e825b0075011e0db81eb028e05dc0f682af053a0742021cf790222393201fc1b7028e05dc079814702ee05ac0f58124805f022c00f8007005e00d601f81ae805f001c045805501ae051c0bb81ed022200bc01a403f80da018c747403b9c8238f40a68e3e8057051c0f680fb01c9007e0a381eb001706dc0824007828e07b401b808b000e05dc0c7904924a21a2c00580108033015c699400f80b23a6c0998e96800f003c003808b03da) (ReplayFast.packedGroup 3 0x68003011618fc0f58001009e002c0f680030c7e022c0008005080e17642ed8369017e07c489a400588c2176a000c08b000618f431f814703da010c000864f05f61e4401480fb042a0194015827b000e059c0028127025619f40eb4005a28e0014004850720d6009c00881bb056a056a003c003000200ac07d8043011618fc0f581ed000e003c87c8012801f003c03891d10255003e0f481331e71001e00180010056010c045863f001e01bc00380d706220172007c0010086000c31e802b042a03ec014808b0c7e051c0f6800f036e005c00a8f4e802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27262 : (runProg 6 (evenMask 217) (s27262,get4 s27262 0) p27262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h20 h24 h27 h64 h72 h78 h80 h88 h100 h103 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27262 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4240,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1286 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2214,(R Z5822 u103 103),Z2214,Z2214⟩,⟨Z2979,Z7122,Z2979,Z2979⟩⟩,⟨⟨Z244,Z4674,Z244,Z244⟩,⟨(R u93 Z1490 93),Z5312,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6252,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3278 64),(R (R Z7341 u24 24) u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4974,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1761 u100 100),(R Z5564 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2551 113),Z6604,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,Z7581,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z5091 u14 14) u78 78),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1996,Z5724,Z1996,Z1996⟩,⟨Z2781,Z6841,Z2781,Z2781⟩,⟨Z4070,Z7701,Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z35,Z4366,Z35,Z35⟩,⟨Z1349,Z5226,Z1349,Z1349⟩,⟨Z2241,Z5849,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z7202,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4730,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1509 29),(R Z5468 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6432,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩,⟨⟨Z585,Z5007,Z585,Z585⟩,⟨Z1823,(R Z5600 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6753,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,Z7624,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5111 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z2053 u8 8),Z5743,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2822,Z6864,Z2822,Z2822⟩,⟨(R (R Z4130 u14 14) u78 78),Z7742,(R (R Z4130 u14 14) u78 78),(R (R Z4130 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4546,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1383 27),Z5261,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u124 Z2274 124),Z6000,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7240,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4922,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),Z5497,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2474 80),(R (R Z6478 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3540,(R (R Z7508 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z605,(R Z5030 u103 103),Z605,Z605⟩,⟨Z1840,Z5620,Z1840,Z1840⟩,⟨(R u124 Z2659 124),Z6795,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3761,(R (R Z7652 u24 24) u88 88),Z3761,Z3761⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2150,(R (R Z5767 u100 100) u103 103),Z2150,Z2150⟩,⟨(R u64 Z2851 64),(R (R Z6972 u24 24) u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨(R (R (R Z4159 u14 14) u78 78) u103 103),Z7777,(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4588 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u124 Z1458 124),Z5283,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3208 u128 128),(R (R Z7308 u24 24) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4956 u100 100),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6544,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,Z7536,Z3593,Z3593⟩⟩,⟨⟨Z750,Z5056,Z750,Z750⟩,⟨Z1961,Z5648,Z1961,Z1961⟩,⟨Z2762,(R (R Z6821 u24 24) u88 88),Z2762,Z2762⟩,⟨Z3852,(R (R Z7674 u24 24) u88 88),Z3852,Z3852⟩⟩,⟨⟨Z1148,(R (R Z5159 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2183,(R Z5789 u103 103),Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z7059,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4183 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R (R Z5183 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2223,(R Z5827 u103 103),Z2223,Z2223⟩,⟨(R u124 Z2986 124),Z7131,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4688,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1494 93),Z5441,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩,⟨⟨(R Z563 u91 91),Z4980,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1770,Z5568,Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z6624,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,Z7588,Z3656,Z3656⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5095 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2003,(R Z5728 u103 103),Z2003,Z2003⟩,⟨Z2785,Z6846,Z2785,Z2785⟩,⟨(R Z4084 u100 100),Z7707,(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4450,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,Z5231,Z1356,Z1356⟩,⟨Z2246,Z5862,Z2246,Z2246⟩,⟨Z3042,Z7206,Z3042,Z3042⟩⟩,⟨⟨Z343,(R (R Z4907 u14 14) u78 78),Z343,Z343⟩,⟨(R u93 Z1531 93),Z5476,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,Z7494,Z3417,Z3417⟩⟩,⟨⟨(R Z591 u16 16),(R Z5012 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1827,Z5604,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6757,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3724,(R (R Z7636 u24 24) u88 88),Z3724,Z3724⟩⟩,⟨⟨(R u20 Z998 20),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u72 Z2076 72),Z5749,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2835,Z6871,Z2835,Z2835⟩,⟨(R (R Z4139 u14 14) u78 78),Z7748,(R (R Z4139 u14 14) u78 78),(R (R Z4139 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R Z4555 u100 100),Z88,Z88⟩,⟨(R u27 Z1414 27),Z5266,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u124 Z2284 124),Z6020,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7250,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4927 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1583 93),Z5508,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z610 80),(R Z5035 u103 103),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R Z1920 u103 103),(R Z5626 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6803,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,(R (R Z7656 u24 24) u88 88),Z3767,Z3767⟩⟩,⟨⟨Z1095,(R (R Z5146 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2158,(R Z5772 u100 100),Z2158,Z2158⟩,⟨Z2867,(R (R Z6976 u24 24) u88 88),Z2867,Z2867⟩,⟨(R (R Z4164 u14 14) u78 78),Z7784,(R (R Z4164 u14 14) u78 78),(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4607,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1474 29),(R Z5290 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6152,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R (R Z7320 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z510 u78 78),Z4960,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,Z7550,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5062 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1969,(R (R Z5709 u100 100) u103 103),Z1969,Z1969⟩,⟨Z2769,(R (R Z6825 u24 24) u88 88),Z2769,Z2769⟩,⟨Z3868,(R (R Z7679 u24 24) u88 88),Z3868,Z3868⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z5164 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2187,Z5797,Z2187,Z2187⟩,⟨Z2946,Z7086,Z2946,Z2946⟩,(R (R Z4187 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4330 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1328,(R (R Z5189 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2230,(R Z5834 u103 103),Z2230,Z2230⟩,⟨Z2991,Z7146,Z2991,Z2991⟩⟩,⟨⟨Z292,Z4696,Z292,Z292⟩,⟨(R u93 Z1498 93),Z5457,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),(R (R Z6401 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,Z7354,Z3326,Z3326⟩⟩,⟨⟨Z568,Z4987,Z568,Z568⟩,⟨(R (R Z1813 u100 100) u103 103),Z5573,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2574,(R (R Z6719 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3680,Z7592,Z3680,Z3680⟩⟩,⟨⟨Z934,(R (R Z5100 u14 14) u78 78),Z934,Z934⟩,⟨Z2033,Z5733,Z2033,Z2033⟩,⟨Z2795,Z6851,Z2795,Z2795⟩,⟨Z4096,Z7715,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4516 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1362 27),(R Z5237 u100 100),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2253,Z5871,Z2253,Z2253⟩,⟨(R u124 Z3082 124),Z7219,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4912 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z5484 u103 103),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2421 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,Z7499,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z597 80),(R Z5019 u100 100),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1831,(R (R Z5609 u100 100) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6769,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R (R Z7641 u24 24) u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z5121 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z2110 109),(R Z5756 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),(R (R Z6905 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨(R (R Z4148 u14 14) u78 78),Z7756,(R (R Z4148 u14 14) u78 78),(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4564 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1419 27),(R Z5270 u100 100),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2302 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7258,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z473,Z4931,Z473,Z473⟩,⟨Z1606,(R Z5513 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6504,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7519,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5042,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1940,(R Z5631 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6810,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3793,(R (R Z7662 u24 24) u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1131,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1131,Z1131⟩,⟨Z2164,(R Z5777 u100 100),Z2164,Z2164⟩,⟨(R Z2887 u128 128),Z6984,(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨(R (R Z4169 u14 14) u78 78),Z7799,(R (R Z4169 u14 14) u78 78),(R (R Z4169 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4620,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u29 Z1478 29),Z5296,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2324 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3261 u128 128),Z7324,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z519,Z4965,Z519,Z519⟩,⟨Z1734,(R Z5550 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6574,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R (R Z7569 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5066 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1974,(R Z5713 u100 100),Z1974,Z1974⟩,⟨Z2773,Z6831,Z2773,Z2773⟩,⟨Z3883,Z7690,Z3883,Z3883⟩⟩,⟨⟨Z1193,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1193,Z1193⟩,⟨Z2197,Z5803,Z2197,Z2197⟩,⟨Z2965,Z7093,Z2965,Z2965⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1344,Z5220,Z1344,Z1344⟩,⟨Z2237,Z5842,Z2237,Z2237⟩,⟨(R u27 Z3018 27),Z7177,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R Z322 u8 8),Z4716,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6416,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3339,Z7363,Z3339,Z3339⟩⟩,⟨⟨Z575,Z5003,Z575,Z575⟩,⟨Z1819,Z5583,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6738,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3691,Z7606,Z3691,Z3691⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R (R Z5105 u14 14) u78 78) u100 100),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨Z2815,Z6858,Z2815,Z2815⟩,⟨Z4120,Z7735,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1375 27),Z5246,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2266 u60 60),(R (R Z5982 u24 24) u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3092 124),(R (R Z7232 u24 24) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4916 u14 14) u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5492,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u64 Z2452 64),(R (R Z6470 u24 24) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3467,(R (R Z7504 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z601,Z5023,Z601,Z601⟩,⟨Z1835,(R Z5615 u100 100),Z1835,Z1835⟩,⟨Z2626,Z6773,Z2626,Z2626⟩,⟨Z3756,(R (R Z7646 u24 24) u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2122 109),(R (R Z5761 u100 100) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,(R (R Z6947 u24 24) u88 88),Z2843,Z2843⟩,⟨(R (R Z4154 u14 14) u78 78),Z7771,(R (R Z4154 u14 14) u78 78),(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4576 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1427 20),(R Z5277 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2312 45),Z6084,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),Z7266,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z488,Z4936,Z488,Z488⟩,⟨(R (R Z1654 u88 88) u128 128),Z5517,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z6535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,Z7526,Z3578,Z3578⟩⟩,⟨⟨(R Z745 u16 16),Z5047,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1948,Z5641,Z1948,Z1948⟩,⟨Z2748,Z6815,Z2748,Z2748⟩,⟨Z3830,(R (R Z7668 u24 24) u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5155 u14 14) u78 78) u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2176,(R Z5782 u100 100),Z2176,Z2176⟩,⟨(R (R Z2891 u88 88) u128 128),Z7016,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨(R (R Z4174 u14 14) u78 78),Z7806,(R (R Z4174 u14 14) u78 78),(R (R Z4174 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1486 93),Z5302,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R Z6246 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u64 Z3268 64),(R (R Z7335 u24 24) u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4970,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1755,Z5558,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R (R Z7573 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5071 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1983,Z5719,Z1983,Z1983⟩,⟨Z2777,Z6835,Z2777,Z2777⟩,⟨(R (R Z4051 u14 14) u78 78),Z7695,(R (R Z4051 u14 14) u78 78),(R (R Z4051 u14 14) u78 78)⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z5173 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,Z5809,Z2210,Z2210⟩,⟨(R Z2972 u60 60),(R (R Z7110 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R Z4224 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4247,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R Z5823 u103 103),Z2217,Z2217⟩,⟨(R u124 Z2983 124),Z7128,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z247,Z4678,Z247,Z247⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z6256,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3279 64),Z7343,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z560,Z4975,Z560,Z560⟩,⟨(R Z1762 u100 100),(R Z5565 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,Z7582,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z897 20),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1998,(R Z5725 u103 103),Z1998,Z1998⟩,⟨Z2782,Z6842,Z2782,Z2782⟩,⟨Z4078,Z7702,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4370,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,(R Z5227 u103 103),Z1353,Z1353⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨(R u124 Z3031 124),(R (R Z7203 u24 24) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4732,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1527 93),(R Z5469 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2396 45),Z6440,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3382,(R (R Z7489 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z586 u16 16),Z5008,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1824,Z5601,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6754,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,(R (R Z7633 u24 24) u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5113 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2070,Z5745,Z2070,Z2070⟩,⟨Z2828,Z6866,Z2828,Z2828⟩,⟨(R (R Z4134 u14 14) u78 78),Z7743,(R (R Z4134 u14 14) u78 78),(R (R Z4134 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4548,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1384 27),Z5262,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2275,Z6004,Z2275,Z2275⟩,⟨(R (R u124 Z3100 124) u128 128),Z7241,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4923,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1569 29),Z5499,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),(R (R Z6480 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3542,(R (R Z7509 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z606,(R Z5031 u103 103),Z606,Z606⟩,⟨(R u45 Z1873 45),Z5621,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u124 Z2665 124),Z6799,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3762,(R (R Z7653 u24 24) u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2151,(R Z5768 u100 100),Z2151,Z2151⟩,⟨Z2852,(R (R Z6973 u24 24) u88 88),Z2852,Z2852⟩,⟨(R (R (R Z4160 u14 14) u78 78) u103 103),Z7778,(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4592 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5284,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2317 109),Z6136,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z7310,Z3209,Z3209⟩⟩,⟨⟨(R Z507 u78 78),Z4957,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5535,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,Z7546,Z3594,Z3594⟩⟩,⟨⟨Z776,(R (R Z5058 u14 14) u78 78),Z776,Z776⟩,⟨Z1962,Z5649,Z1962,Z1962⟩,⟨Z2763,(R (R Z6822 u24 24) u88 88),Z2763,Z2763⟩,⟨Z3854,(R (R Z7675 u24 24) u88 88),Z3854,Z3854⟩⟩,⟨⟨Z1160,(R (R Z5160 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2184,(R Z5792 u103 103),Z2184,Z2184⟩,⟨(R u113 Z2933 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4184 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R (R Z5185 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2224,(R Z5830 u103 103),Z2224,Z2224⟩,⟨(R u124 Z2987 124),Z7137,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4691,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1495 93),Z5442,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7348,Z3320,Z3320⟩⟩,⟨⟨(R Z564 u91 91),(R Z4983 u103 103),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨(R u113 Z2556 113),Z6656,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z7589,Z3672,Z3672⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5096 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2030,(R Z5730 u103 103),Z2030,Z2030⟩,⟨Z2786,Z6848,Z2786,Z2786⟩,⟨(R Z4091 u103 103),Z7708,(R Z4091 u103 103),(R Z4091 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,Z5233,Z1357,Z1357⟩,⟨Z2247,Z5864,Z2247,Z2247⟩,⟨(R Z3051 u91 91),Z7208,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4908 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1533 93),Z5477,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3432,Z7495,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z5013 u100 100) u103 103),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1828,Z5606,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3726,(R (R Z7637 u24 24) u88 88),Z3726,Z3726⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z5118 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5752,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2836 u103 103),Z6872,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R (R Z4140 u14 14) u78 78),Z7749,(R (R Z4140 u14 14) u78 78),(R (R Z4140 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4556 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 (R u20 Z1415 20) 27),Z5267,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u124 Z2287 124),Z6024,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7251,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z455,Z4928,Z455,Z455⟩,⟨(R u93 Z1593 93),Z5510,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3566,Z7515,Z3566,Z3566⟩⟩,⟨⟨Z611,Z5038,Z611,Z611⟩,⟨Z1924,(R Z5627 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3771,(R (R Z7657 u24 24) u88 88),Z3771,Z3771⟩⟩,⟨⟨Z1101,(R (R Z5147 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2159,(R Z5773 u100 100),Z2159,Z2159⟩,⟨Z2869,(R (R Z6977 u24 24) u88 88),Z2869,Z2869⟩,⟨(R (R Z4166 u14 14) u78 78),Z7788,(R (R Z4166 u14 14) u78 78),(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4608,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1475 29),(R Z5291 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3258 u128 128),Z7321,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4961,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,Z7558,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5063 u14 14) u78 78) u100 100),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1971,(R Z5710 u100 100),Z1971,Z1971⟩,⟨Z2770,(R (R Z6826 u24 24) u88 88),Z2770,Z2770⟩,⟨Z3875,(R (R Z7680 u24 24) u88 88),Z3875,Z3875⟩⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2188,Z5798,Z2188,Z2188⟩,⟨Z2953,Z7088,Z2953,Z2953⟩,(R (R Z4188 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4332 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R (R Z5192 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2232,(R Z5837 u103 103),Z2232,Z2232⟩,⟨Z2997,Z7152,Z2997,Z2997⟩⟩,⟨⟨(R Z298 u78 78),Z4702,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1499 93),Z5458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,(R (R Z6402 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3327,Z7356,Z3327,Z3327⟩⟩,⟨⟨Z569,Z4989,Z569,Z569⟩,⟨(R (R Z1814 u100 100) u103 103),Z5575,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2575,Z6725,Z2575,Z2575⟩,⟨Z3682,Z7597,Z3682,Z3682⟩⟩,⟨⟨Z936,(R (R Z5101 u14 14) u78 78),Z936,Z936⟩,⟨Z2035,Z5734,Z2035,Z2035⟩,⟨Z2796,Z6853,Z2796,Z2796⟩,⟨Z4099,Z7724,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4518,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1368 27),Z5241,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2255,Z5964,Z2255,Z2255⟩,⟨(R u124 Z3086 124),(R (R Z7227 u24 24) u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1555 29),(R Z5486 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,(R (R Z7501 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z598 80),(R Z5020 u100 100),(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1832,(R Z5611 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3737,(R (R Z7643 u24 24) u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z5122 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z2115 109),(R Z5757 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z6906,Z2840,Z2840⟩,⟨(R (R (R Z4150 u14 14) u78 78) u100 100),Z7757,(R (R (R Z4150 u14 14) u78 78) u100 100),(R (R (R Z4150 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4567 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 (R u20 Z1421 20) 27),(R Z5271 u100 100),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u45 Z2304 45),Z6058,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7259,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z475,Z4932,Z475,Z475⟩,⟨(R (R Z1627 u16 16) u24 24),Z5514,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),Z6506,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,Z7522,Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5043,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1943,Z5633,Z1943,Z1943⟩,⟨Z2731,Z6811,Z2731,Z2731⟩,⟨Z3794,(R (R Z7663 u24 24) u88 88),Z3794,Z3794⟩⟩,⟨⟨Z1140,(R (R (R Z5151 u14 14) u78 78) u100 100),Z1140,Z1140⟩,⟨Z2170,(R Z5778 u100 100),Z2170,Z2170⟩,⟨(R (R Z2888 u88 88) u128 128),Z6985,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨(R (R Z4170 u14 14) u78 78),Z7803,(R (R Z4170 u14 14) u78 78),(R (R Z4170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4636 u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1483 29),Z5298,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6189,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R (R Z7332 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u27 Z522 27),Z4966,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1735,Z5552,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6576,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R (R Z7570 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z5067 u14 14) u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1975,(R Z5715 u100 100),Z1975,Z1975⟩,⟨Z2774,Z6832,Z2774,Z2774⟩,⟨Z3885,Z7691,Z3885,Z3885⟩⟩,⟨⟨(R Z1195 u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z5805,Z2198,Z2198⟩,⟨(R Z2967 u60 60),(R (R Z7095 u24 24) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R Z4214 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4356,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1345,Z5222,Z1345,Z1345⟩,⟨Z2238,Z5843,Z2238,Z2238⟩,⟨(R Z3020 u60 60),Z7179,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z323 u8 8),Z4718,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1504 29),Z5463,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6418,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩,⟨⟨Z579,(R Z5004 u103 103),Z579,Z579⟩,⟨Z1820,Z5586,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6742,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3708,Z7612,Z3708,Z3708⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5108 u14 14) u78 78),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2817,Z6860,Z2817,Z2817⟩,⟨(R (R Z4122 u14 14) u78 78),Z7736,(R (R Z4122 u14 14) u78 78),(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4532,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1380 27),(R Z5258 u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R Z2268 u60 60),(R (R Z5984 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3093 124),(R (R Z7233 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4917 u14 14) u78 78),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5493,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R Z2457 u16 16),(R (R Z6472 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3527,(R (R Z7505 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z602 80),Z5025,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1836,(R Z5616 u100 100),Z1836,Z1836⟩,⟨Z2628,Z6774,Z2628,Z2628⟩,⟨Z3758,(R (R Z7647 u24 24) u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5138 u14 14) u78 78) u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2133,(R (R Z5762 u100 100) u103 103),Z2133,Z2133⟩,⟨(R u64 Z2845 64),Z6948,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨(R (R Z4155 u14 14) u78 78),Z7772,(R (R Z4155 u14 14) u78 78),(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4583 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1430 20),Z5279,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3205 u128 128),Z7272,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z495,Z4952,Z495,Z495⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7528,Z3579,Z3579⟩⟩,⟨⟨(R Z746 u16 16),Z5049,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1951,Z5643,Z1951,Z1951⟩,⟨Z2749,(R (R Z6818 u24 24) u88 88),Z2749,Z2749⟩,⟨Z3843,(R (R Z7669 u24 24) u88 88),Z3843,Z3843⟩⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5156 u14 14) u78 78) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2177,(R Z5784 u100 100),Z2177,Z2177⟩,⟨(R (R Z2892 u88 88) u128 128),Z7039,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨(R (R Z4175 u14 14) u78 78),Z7818,(R (R Z4175 u14 14) u78 78),(R (R Z4175 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1487 93),Z5305,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R Z6247 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3272 64),(R (R Z7336 u24 24) u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z542,(R Z4971 u103 103),Z542,Z542⟩,⟨Z1756,(R Z5560 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,(R (R Z7576 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5072 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1984,Z5720,Z1984,Z1984⟩,⟨Z2778,Z6836,Z2778,Z2778⟩,⟨(R (R Z4052 u14 14) u78 78),Z7697,(R (R Z4052 u14 14) u78 78),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨(R Z1199 u88 88),(R (R Z5174 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z5812,Z2211,Z2211⟩,⟨(R u124 Z2973 124),(R (R Z7111 u24 24) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1304 u91 91),(R (R Z5181 u14 14) u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2218,(R Z5824 u103 103),Z2218,Z2218⟩,⟨(R u124 Z2984 124),Z7129,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4679,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1492 93),Z5437,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6260,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3280 64),Z7344,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z561 u91 91),Z4977,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1763,Z5566,Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z6614,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7583,Z3649,Z3649⟩⟩,⟨⟨Z926,(R (R Z5093 u14 14) u78 78),Z926,Z926⟩,⟨Z1999,(R Z5726 u103 103),Z1999,Z1999⟩,⟨Z2783,Z6843,Z2783,Z2783⟩,⟨Z4080,Z7705,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4416,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1354,Z5229,Z1354,Z1354⟩,⟨Z2243,Z5858,Z2243,Z2243⟩,⟨(R u124 Z3033 124),Z7204,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4904 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1528 93),(R Z5471 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z6450 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3384,Z7490,Z3384,Z3384⟩⟩,⟨⟨(R Z588 u16 16),Z5010,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1825,Z5602,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6755,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R (R Z7634 u24 24) u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5114 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u72 Z2071 72),Z5746,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2831,Z6869,Z2831,Z2831⟩,⟨(R (R Z4135 u14 14) u78 78),Z7745,(R (R Z4135 u14 14) u78 78),(R (R Z4135 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1385 27),Z5263,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u124 Z2278 124),Z6008,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7248,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4924,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1581 93),Z5501,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2479 80),(R (R Z6482 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3543,(R (R Z7510 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u80 Z608 80),(R Z5032 u103 103),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u109 Z1905 109),Z5623,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6800,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3763,(R (R Z7654 u24 24) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R Z5769 u100 100),Z2156,Z2156⟩,⟨(R u64 Z2854 64),(R (R Z6974 u24 24) u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨(R (R Z4162 u14 14) u78 78),Z7782,(R (R Z4162 u14 14) u78 78),(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1469 29),(R Z5286 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7311,Z3211,Z3211⟩⟩,⟨⟨(R Z508 u78 78),(R Z4958 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7547,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z5059 u14 14) u78 78),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1963,Z5652,Z1963,Z1963⟩,⟨Z2764,(R (R Z6823 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3861,(R (R Z7676 u24 24) u88 88),Z3861,Z3861⟩⟩,⟨⟨Z1167,(R (R Z5161 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2185,(R Z5794 u103 103),Z2185,Z2185⟩,⟨(R u113 Z2934 113),Z7084,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4185 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,(R (R Z5186 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2225,(R Z5831 u103 103),Z2225,Z2225⟩,⟨(R u124 Z2988 124),Z7138,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4692,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1496 93),(R Z5454 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6384,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z7350,Z3323,Z3323⟩⟩,⟨⟨Z565,Z4985,Z565,Z565⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,Z7590,Z3675,Z3675⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5097 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2031,(R Z5731 u103 103),Z2031,Z2031⟩,⟨Z2787,Z6849,Z2787,Z2787⟩,⟨Z4094,Z7709,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨Z2249,Z5865,Z2249,Z2249⟩,⟨(R u124 Z3080 124),Z7212,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4910 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1535 93),Z5480,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3434,Z7496,Z3434,Z3434⟩⟩,⟨⟨Z593,(R Z5015 u100 100),Z593,Z593⟩,⟨Z1829,Z5607,Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3729,(R (R Z7638 u24 24) u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2083,(R (R Z5753 u100 100) u103 103),Z2083,Z2083⟩,⟨(R Z2837 u103 103),Z6875,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨(R (R Z4146 u14 14) u78 78),Z7751,(R (R Z4146 u14 14) u78 78),(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4560 u100 100) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1416 27),(R Z5268 u100 100),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R Z2290 u100 100),Z6032,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7255,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z459,(R Z4929 u103 103),Z459,Z459⟩,⟨(R u93 Z1594 93),(R Z5511 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z6498,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3569,Z7516,Z3569,Z3569⟩⟩,⟨⟨Z615,Z5040,Z615,Z615⟩,⟨Z1936,(R Z5628 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6807,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3773,(R (R Z7660 u24 24) u88 88),Z3773,Z3773⟩⟩,⟨⟨Z1114,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1114,Z1114⟩,⟨Z2160,(R Z5774 u100 100),Z2160,Z2160⟩,⟨Z2872,(R (R Z6979 u24 24) u88 88),Z2872,Z2872⟩,⟨(R (R Z4167 u14 14) u78 78),Z7797,(R (R Z4167 u14 14) u78 78),(R (R Z4167 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1476 29),Z5293,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3259 u128 128),Z7322,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z512,Z4962,Z512,Z512⟩,⟨Z1723,Z5541,Z1723,Z1723⟩,⟨Z2522,Z6570,Z2522,Z2522⟩,⟨Z3616,(R (R Z7567 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z5064 u14 14) u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1972,(R Z5711 u100 100),Z1972,Z1972⟩,⟨Z2771,Z6829,Z2771,Z2771⟩,⟨Z3880,Z7688,Z3880,Z3880⟩⟩,⟨⟨Z1174,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1174,Z1174⟩,⟨Z2189,Z5801,Z2189,Z2189⟩,⟨Z2956,Z7089,Z2956,Z2956⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,Z5211,Z1330,Z1330⟩,⟨Z2235,Z5839,Z2235,Z2235⟩,⟨Z2999,Z7154,Z2999,Z2999⟩⟩,⟨⟨Z300,Z4706,Z300,Z300⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z7357,Z3333,Z3333⟩⟩,⟨⟨Z573,Z4990,Z573,Z573⟩,⟨(R Z1815 u100 100),Z5576,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2576 49),Z6734,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,Z7602,Z3684,Z3684⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R (R Z5102 u14 14) u78 78),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z2036,Z5736,Z2036,Z2036⟩,⟨Z2797,Z6856,Z2797,Z2797⟩,⟨Z4115,Z7733,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4520,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1369 27),Z5242,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2257,Z5968,Z2257,Z2257⟩,⟨(R u124 Z3087 124),(R (R Z7228 u24 24) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4914 u14 14) u78 78),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1556 29),Z5489,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z6466 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3464,(R (R Z7502 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z599,(R Z5021 u103 103),Z599,Z599⟩,⟨Z1833,(R Z5612 u100 100),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6771,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3738,(R (R Z7644 u24 24) u88 88),Z3738,Z3738⟩⟩,⟨⟨Z1042,(R (R Z5123 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 Z2116 109),(R Z5759 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z6918,Z2841,Z2841⟩,⟨(R (R (R Z4151 u14 14) u78 78) u100 100),Z7769,(R (R (R Z4151 u14 14) u78 78) u100 100),(R (R (R Z4151 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4568 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1424 20),(R Z5273 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2306 45),Z6068,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7262,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z479,Z4933,Z479,Z479⟩,⟨(R u80 Z1638 80),Z5515,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2509 113),Z6533,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7524,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5045,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1945,Z5634,Z1945,Z1945⟩,⟨Z2734,Z6812,Z2734,Z2734⟩,⟨Z3799,(R (R Z7664 u24 24) u88 88),Z3799,Z3799⟩⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5152 u14 14) u78 78) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2171,(R Z5779 u100 100),Z2171,Z2171⟩,⟨(R Z2889 u88 88),Z6987,(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨(R (R Z4171 u14 14) u78 78),Z7804,(R (R Z4171 u14 14) u78 78),(R (R Z4171 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4644 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3266 64),(R (R Z7333 u24 24) u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u27 Z524 27),Z4968,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1736,Z5555,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6580,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R Z7571 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5068 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1976,(R Z5717 u103 103),Z1976,Z1976⟩,⟨Z2775,Z6833,Z2775,Z2775⟩,⟨(R (R Z4049 u14 14) u78 78),Z7692,(R (R Z4049 u14 14) u78 78),(R (R Z4049 u14 14) u78 78)⟩⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5171 u14 14) u78 78) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z5806,Z2199,Z2199⟩,⟨(R Z2969 u60 60),(R (R Z7107 u24 24) u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1347,Z5224,Z1347,Z1347⟩,⟨Z2239,Z5845,Z2239,Z2239⟩,⟨(R u124 Z3026 124),Z7180,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4720,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1505 29),(R Z5466 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z6420,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3352,Z7370,Z3352,Z3352⟩⟩,⟨⟨Z580,Z5005,Z580,Z580⟩,⟨Z1821,(R Z5598 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6748,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,Z7613,Z3710,Z3710⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5109 u14 14) u78 78),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,⟨Z2818,Z6861,Z2818,Z2818⟩,⟨(R (R Z4123 u14 14) u78 78),Z7738,(R (R Z4123 u14 14) u78 78),(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1381 27),Z5259,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2269,Z5992,Z2269,Z2269⟩,⟨(R u124 Z3094 124),Z7238,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4919 u14 14) u78 78),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5494,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u80 Z2468 80),(R (R Z6474 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3528,(R (R Z7506 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z603 80),Z5027,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1837,(R Z5617 u103 103),Z1837,Z1837⟩,⟨(R u20 Z2647 20),Z6793,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3759,(R (R Z7648 u24 24) u88 88),Z3759,Z3759⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2136,(R (R Z5764 u100 100) u103 103),Z2136,Z2136⟩,⟨Z2846,Z6950,Z2846,Z2846⟩,⟨(R (R Z4156 u14 14) u78 78),Z7773,(R (R Z4156 u14 14) u78 78),(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4584 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u124 Z1452 124),Z5280,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3206 u128 128),Z7274,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z501,Z4953,Z501,Z501⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5520,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6540,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,Z7532,Z3589,Z3589⟩⟩,⟨⟨(R Z747 u16 16),Z5052,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,⟨Z2750,(R (R Z6819 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3847,(R (R Z7670 u24 24) u88 88),Z3847,Z3847⟩⟩,⟨⟨Z1146,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨Z2179,(R Z5785 u100 100),Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z7054,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R (R Z4176 u14 14) u78 78),Z7819,(R (R Z4176 u14 14) u78 78),(R (R Z4176 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1488 93),Z5308,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3273 64),(R (R Z7338 u24 24) u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z547,Z4972,Z547,Z547⟩,⟨(R Z1759 u100 100),(R Z5561 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2549 113),Z6596,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3639,Z7578,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1987,Z5721,Z1987,Z1987⟩,⟨Z2779,Z6839,Z2779,Z2779⟩,⟨Z4062,Z7699,Z4062,Z4062⟩⟩,⟨⟨Z1254,(R (R Z5176 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,⟨(R u124 Z2975 124),(R (R Z7112 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R (R Z5182 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2220,(R Z5826 u103 103),Z2220,Z2220⟩,⟨(R u124 Z2985 124),Z7130,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4687,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6272,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3284 64),Z7345,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z562 u91 91),Z4978,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,Z7585,Z3651,Z3651⟩⟩,⟨⟨Z927,(R (R (R Z5094 u14 14) u78 78) u103 103),Z927,Z927⟩,⟨Z2001,(R Z5727 u103 103),Z2001,Z2001⟩,⟨Z2784,Z6845,Z2784,Z2784⟩,⟨(R Z4083 u100 100),Z7706,(R Z4083 u100 100),(R Z4083 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨Z2244,Z5859,Z2244,Z2244⟩,⟨Z3037,Z7205,Z3037,Z3037⟩⟩,⟨⟨Z340,(R (R Z4906 u14 14) u78 78),Z340,Z340⟩,⟨(R u93 Z1530 93),Z5474,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),(R (R Z6452 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3385,Z7491,Z3385,Z3385⟩⟩,⟨⟨(R Z590 u16 16),Z5011,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1826,Z5603,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6756,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3721,(R (R Z7635 u24 24) u88 88),Z3721,Z3721⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z5116 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u72 Z2072 72),Z5748,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2834 u103 103),Z6870,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R (R Z4138 u14 14) u78 78),Z7746,(R (R Z4138 u14 14) u78 78),(R (R Z4138 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4552,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨(R u124 Z2280 124),Z6012,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7249,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4926,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1582 93),Z5505,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u128 128),(R (R Z6484 u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3563,Z7512,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z609 80),(R Z5034 u103 103),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u109 Z1906 109),Z5624,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6801,Z2681,Z2681⟩,⟨Z3764,(R (R Z7655 u24 24) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1091,(R (R Z5144 u14 14) u78 78),Z1091,Z1091⟩,⟨Z2157,(R Z5770 u100 100),Z2157,Z2157⟩,⟨(R u64 Z2857 64),(R (R Z6975 u24 24) u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩,⟨(R (R Z4163 u14 14) u78 78),Z7783,(R (R Z4163 u14 14) u78 78),(R (R Z4163 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4599,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1473 29),(R Z5288 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z7314,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z509,Z4959,Z509,Z509⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5537,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,Z7549,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z5060 u14 14) u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1967,(R Z5708 u100 100),Z1967,Z1967⟩,⟨Z2768,(R (R Z6824 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3866,(R (R Z7678 u24 24) u88 88),Z3866,Z3866⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z5163 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2186,(R Z5795 u103 103),Z2186,Z2186⟩,⟨Z2942,Z7085,Z2942,Z2942⟩,(R (R Z4186 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R Z5188 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2229,(R Z5833 u103 103),Z2229,Z2229⟩,⟨Z2990,Z7145,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z289 72),Z4694,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1497 93),Z5455,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z6388,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,Z7353,Z3325,Z3325⟩⟩,⟨⟨Z567,Z4986,Z567,Z567⟩,⟨(R (R Z1812 u100 100) u103 103),Z5572,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2558 113),Z6676,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,Z7591,Z3677,Z3677⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5098 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2032,Z5732,Z2032,Z2032⟩,⟨Z2790,Z6850,Z2790,Z2790⟩,⟨Z4095,Z7713,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4466,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,Z5236,Z1359,Z1359⟩,⟨Z2251,Z5868,Z2251,Z2251⟩,⟨(R u124 Z3081 124),Z7217,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1553,(R Z5483 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2420 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,Z7498,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z596 80),(R Z5017 u100 100),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1830,(R Z5608 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6768,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,(R (R Z7639 u24 24) u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z5120 u14 14) u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z2084 45),(R Z5754 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2838 u103 103),Z6887,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨(R (R Z4147 u14 14) u78 78),Z7754,(R (R Z4147 u14 14) u78 78),(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4563 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 (R u20 Z1418 20) 27),(R (R Z5269 u100 100) u103 103),(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u45 Z2298 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7257,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z462,Z4930,Z462,Z462⟩,⟨(R u93 Z1595 93),Z5512,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6500,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,Z7517,Z3570,Z3570⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5041,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1937,(R Z5630 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6808,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3774,(R (R Z7661 u24 24) u88 88),Z3774,Z3774⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2162,(R Z5775 u100 100),Z2162,Z2162⟩,⟨Z2878,Z6982,Z2878,Z2878⟩,⟨(R (R Z4168 u14 14) u78 78),Z7798,(R (R Z4168 u14 14) u78 78),(R (R Z4168 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4619,Z141,Z141⟩,⟨(R u29 Z1477 29),Z5294,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3260 u128 128),Z7323,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u27 Z518 27),Z4964,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1733,(R Z5549 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6572,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,(R (R Z7568 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1973,(R Z5712 u100 100),Z1973,Z1973⟩,⟨Z2772,Z6830,Z2772,Z2772⟩,⟨Z3881,Z7689,Z3881,Z3881⟩⟩,⟨⟨Z1186,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1186,Z1186⟩,⟨Z2191,Z5802,Z2191,Z2191⟩,⟨Z2964,Z7092,Z2964,Z2964⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4336,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1335,Z5217,Z1335,Z1335⟩,⟨Z2236,Z5841,Z2236,Z2236⟩,⟨(R u27 Z3017 27),(R (R Z7176 u24 24) u88 88),(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨Z320,Z4714,Z320,Z320⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),Z6412,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,Z7362,Z3335,Z3335⟩⟩,⟨⟨Z574,(R Z5002 u100 100),Z574,Z574⟩,⟨(R Z1817 u103 103),Z5582,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z6737,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3688,Z7605,Z3688,Z3688⟩⟩,⟨⟨(R u27 (R u20 Z944 20) 27),(R (R Z5104 u14 14) u78 78),(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z2038,Z5737,Z2038,Z2038⟩,⟨Z2807,Z6857,Z2807,Z2807⟩,⟨Z4116,Z7734,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4524 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1370 27),Z5245,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2260,Z5980,Z2260,Z2260⟩,⟨(R u124 Z3088 124),(R (R Z7231 u24 24) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4915 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1557 29),Z5490,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2443 64),(R (R Z6468 u24 24) u88 88),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3465,(R (R Z7503 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z600,Z5022,Z600,Z600⟩,⟨Z1834,(R Z5613 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6772,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3741,(R (R Z7645 u24 24) u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),(R Z5760 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2842 64),Z6946,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨(R (R (R Z4152 u14 14) u78 78) u100 100),Z7770,(R (R (R Z4152 u14 14) u78 78) u100 100),(R (R (R Z4152 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4575 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1425,(R Z5275 u100 100),Z1425,Z1425⟩,⟨(R u45 Z2308 45),Z6080,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,Z7265,Z3158,Z3158⟩⟩,⟨⟨Z483,Z4935,Z483,Z483⟩,⟨(R u80 Z1644 80),Z5516,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),Z6534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3577,Z7525,Z3577,Z3577⟩⟩,⟨⟨Z724,Z5046,Z724,Z724⟩,⟨Z1946,Z5637,Z1946,Z1946⟩,⟨Z2742,Z6813,Z2742,Z2742⟩,⟨Z3823,(R (R Z7667 u24 24) u88 88),Z3823,Z3823⟩⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5153 u14 14) u78 78) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2173,(R Z5781 u100 100),Z2173,Z2173⟩,⟨(R (R Z2890 u88 88) u128 128),Z6989,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨(R (R Z4172 u14 14) u78 78),Z7805,(R (R Z4172 u14 14) u78 78),(R (R Z4172 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4648 u103 103),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1485 93),Z5301,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6244,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3267 64),(R (R Z7334 u24 24) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4969 u100 100),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1737,Z5557,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,(R (R Z7572 u24 24) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5069 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1978,Z5718,Z1978,Z1978⟩,⟨Z2776,Z6834,Z2776,Z2776⟩,⟨(R (R Z4050 u14 14) u78 78),Z7694,(R (R Z4050 u14 14) u78 78),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨(R Z1197 u88 88),(R (R Z5172 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z5807,Z2209,Z2209⟩,⟨(R Z2970 u60 60),(R (R Z7108 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1348,(R Z5225 u100 100),Z1348,Z1348⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨(R u124 Z3028 124),Z7181,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4729,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1507 29),(R Z5467 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6424,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,Z7371,Z3359,Z3359⟩⟩,⟨⟨Z581,Z5006,Z581,Z581⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z6752 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3713,Z7615,Z3713,Z3713⟩⟩,⟨⟨(R Z988 u91 91),(R (R Z5110 u14 14) u78 78),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨Z2820,Z6863,Z2820,Z2820⟩,⟨(R (R Z4124 u14 14) u78 78),Z7741,(R (R Z4124 u14 14) u78 78),(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4538,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1382 27),(R Z5260 u103 103),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u124 Z2271 124),Z5996,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3098 124),Z7239,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4920 u14 14) u78 78),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1567 29),Z5495,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R (R Z6476 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3536,(R (R Z7507 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u80 Z604 80),Z5028,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1838,Z5618,Z1838,Z1838⟩,⟨(R Z2649 u60 60),(R (R Z6794 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3760,(R (R Z7649 u24 24) u88 88),Z3760,Z3760⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2146,(R (R Z5766 u100 100) u103 103),Z2146,Z2146⟩,⟨(R u64 Z2848 64),(R (R Z6959 u24 24) u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨(R (R (R Z4158 u14 14) u78 78) u103 103),Z7776,(R (R (R Z4158 u14 14) u78 78) u103 103),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4587 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u124 Z1455 124),Z5281,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6126,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3207 u128 128),Z7276,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z505,Z4955,Z505,Z505⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6542,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,Z7533,Z3591,Z3591⟩⟩,⟨⟨(R Z748 u16 16),Z5053,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1960,Z5646,Z1960,Z1960⟩,⟨Z2754,(R (R Z6820 u24 24) u88 88),Z2754,Z2754⟩,⟨Z3848,(R (R Z7673 u24 24) u88 88),Z3848,Z3848⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2180,(R Z5788 u100 100),Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R (R Z4182 u14 14) u78 78),Z7833,(R (R Z4182 u14 14) u78 78),(R (R Z4182 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1489 93),Z5309,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6250,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3274 64),(R (R Z7339 u24 24) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z556,Z4973,Z556,Z556⟩,⟨(R Z1760 u100 100),(R Z5562 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2550 113),Z6602,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,Z7580,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5089 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1990,Z5723,Z1990,Z1990⟩,⟨Z2780,Z6840,Z2780,Z2780⟩,⟨Z4069,Z7700,Z4069,Z4069⟩⟩,⟨⟨(R u29 (R u27 Z1255 27) 29),(R (R Z5177 u14 14) u78 78),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2213,Z5816,Z2213,Z2213⟩,⟨(R u124 Z2976 124),(R (R Z7116 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4238⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27262 ok27262)
