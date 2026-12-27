import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s30838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 7822230222052832739358) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 882790749182656534) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9003083046053221351444) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989884648439812) (lf 1008892084880957468) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 7084369475098456277038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 1130534360165761072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976937) (lf 8707691955289546227748) (lf 7449976937) (lf 7449976937))) (node (node (lf 96766553849992) (lf 1008905279020490804) (lf 96766553849992) (lf 96766553849992)) (node (lf 9002839869819446395028) (lf 7822338327135587500096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 1071984265065775208) (lf 16443416773) (lf 16443416773)) (node (lf 2007225) (lf 8560181070686570725444) (lf 2007225) (lf 2007225))) (node (node (lf 237595) (lf 6641602571436743295004) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1130504670935449612) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1153052355618258952) (lf 15101305045) (lf 15101305045)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3211639) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 7527172388865490616350) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 792723697592205339) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8781397859094644441110) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997285959254020) (lf 900806791725080606) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 7822338317239982850094) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 1130533261190987832) (lf 16040730827) (lf 16040730827)) (node (lf 7986896947) (lf 8781713118765142343716) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946329107) (lf 954870336271843392) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 9371900864724097204300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650887) (lf 1130537662861443182) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884026638398) (lf 9076734941847163109446) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 738675560569667598) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 6051207674188580175886) (lf 1827031) (lf 1827031)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 7822203208151649861676) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 1130500274633703462) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 8560181045397803286550) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 819749701120606252) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 7822284277342989189172) (lf 1450159) (lf 1450159)) (node (lf 1712209) (lf 1071964473856475204) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 8707800048277673082928) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1144024264971190339) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515703) (lf 1130494775062216712) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 7674521149379438624776) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 1153052362329145452) (lf 3195139) (lf 3195139))) (node (node (lf 6510092317) (lf 7896107269240841109532) (lf 6510092317) (lf 6510092317)) (node (lf 12819292319) (lf 1071941932995690510) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1153051256509267982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 810733699330375708) (lf 4764852231) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 7527172396562072010796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 1130538757541249062) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 7674593222366639472676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433743) (lf 900827139535339566) (lf 1433743) (lf 1433743)) (node (lf 31339638579237) (lf 9371810780636921724982) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 1130537660177088582) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 7674737348549831868472) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963857191810515078) (lf 1144031966183538774) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548467) (lf 1130533257969762312) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 8707745983091911983112) (lf 1728715) (lf 1728715)) (lf 3293453)) (node (node (lf 12148056197) (lf 7895981169550786134046) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 936833944576983060) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8707691946493453205524) (lf 1876069) (lf 1876069)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7084369466302363254814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 936833944711200790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 6789140491931134230550) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004101) (lf 774708756708950046) (lf 13490004101) (lf 13490004101)) (node (lf 26941189316623) (lf 7896026214343152943150) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 1107982275759226928) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 8707745998485074772004) (lf 7449944113) (lf 7449944113))) (node (node (lf 114361021612168) (lf 900827140072210486) (lf 114361021612168) (lf 114361021612168)) (node (lf 31339772796967) (lf 7896161332227578953792) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1108013062084804712) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913526968) (lf 8560226106682844512324) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1286299) (lf 7822194192156302082076) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 1130512367516958732) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 7674521151578461880332) (lf 14832803997) (lf 14832803997)) (lf 3326247))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 9371846796239801221150) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874311) (lf 882795697320525860) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1153018271696814102) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 918841536971112478) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 7896161322331974303790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 1130538758749208632) (lf 16040845521) (lf 16040845521)) (node (lf 9224480056519836713138) (lf 8707755006783841157158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704491029) (lf 1008911880586788928) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 9371954912317672259668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 140754334629998) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 1153051260267364422) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 855771350710796430) (lf 7084369465202851627036) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 1130500273023090702) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 6125057700878335901710) (lf 1826975) (lf 1826975)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 7527082324569524437036) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 891803996086911014) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 8707800033984021921814) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 900827139401121836) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953460909) (lf 8265042163909842763828) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 1130538759554515012) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 8781695110963702595632) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3691241495) (lf 963882476215304259) (lf 3691241495) (lf 3691241495)) (node (lf 1581241) (lf 1130504670667014152) (lf 1581241) (lf 1581241)) (node (lf 778267) (lf 7305658325498614562824) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 319523) (lf 7896125283639350624284) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 140754333843470) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 6493992585651732906004) (lf 1876163) (lf 1876163)) (lf 3424585))) (node (node (node (lf 9597689991) (lf 878307490923020316) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 7822338316140471222316) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 882802294390292528) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 7231916400593078714404) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 1008901980485607470) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 9371846809433940754486) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 140754334302278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896681) (lf 8560226100085774745656) (lf 16577896681) (lf 16577896681))) (node (node (lf 7896026205551422750854) (lf 6346391615862070296604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1130537656016338952) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131)) (lf 3391773)) (node (node (lf 125906229502117) (lf 6715398556030482104350) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1062934734143586324) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8560172037099036901396) (lf 7047258149) (lf 7047258149)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 8264961087021922041886) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 1062934734277804054) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 8560027923010472411158) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 810737553727979550) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 7527136368864564609070) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 882806692436803640) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315529777) (lf 8560226089090658467876) (lf 7315529777) (lf 7315529777))) (node (node (lf 82814444134824463330082835) (lf 1008906378532118582) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258023) (lf 9371909865326282195008) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672326) (lf 1130534364192292972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 208914994790492) (lf 8707908145663846449220) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1286173) (lf 6715398554930970476572) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 1130531059214909452) (lf 499757) (lf 499757)) (node (lf 8523620447) (lf 1153022669072302092) (lf 8523620447) (lf 8523620447)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 9371864810638310735902) (lf 15637880969) (lf 15637880969)) (node (lf 44535120437257) (lf 1130531060825522212) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1153022669743390742) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246853) (lf 1008895937332641822) (lf 10537246853) (lf 10537246853)) (node (lf 3288719405) (lf 9371909855430677545006) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 891820488761327684) (lf 16040648847) (lf 16040648847)) (node (lf 7852564533) (lf 1153051258119880742) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626131) (lf 1144019869408149568) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 1130481580922486792) (lf 4362543159) (lf 4362543159)) (node (lf 15101255881) (lf 140754334695542) (lf 15101255881) (lf 15101255881)) (node (lf 9408965512754617893054) (lf 8781713142954398154832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253981) (lf 8264961085922410414108) (lf 253981) (lf 253981)) (node (lf 4228243487) (lf 891797947900542990) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 7305649321597894688782) (lf 17248821471) (lf 17248821471)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 711654507528044572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 7379517379178834346028) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1044926383417786406) (lf 128107132035269) (lf 128107132035269)) (node (lf 893005) (lf 1153049058022850582) (lf 893005) (lf 893005))) (node (node (lf 10671480971) (lf 954857689941966892) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 9371864822732938641460) (lf 12282405043) (lf 12282405043)) (node (lf 1712333) (lf 1130517868967493702) (lf 1712333) (lf 1712333)) (node (lf 16577880247) (lf 1153051258790969392) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447049751) (lf 1144026463994478659) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 891787497707888648) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 7305739390291907379208) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 1130494775867523092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 8560027921910960783380) (lf 1892547) (lf 1892547)) (lf 3440973))) (node (node (node (lf 10134610055) (lf 918823944650850332) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 7896161321232462676012) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 936845489918836784) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 8707655926492527198244) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026924173) (lf 864790088998453300) (lf 14026924173) (lf 14026924173)) (node (lf 93091568025198314593337364) (lf 8265096208204882935862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200348022960848916) (lf 1130533262801600592) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249001657) (lf 8707908139066776682552) (lf 17249001657) (lf 17249001657))) (node (node (lf 188425) (lf 7084261378811794538524) (lf 188425) (lf 188425)) (node (lf 1466539) (lf 140754333794312) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 8707800026287440527368) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 56628540203047) (lf 7822203200455068467230) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1130537656821645332) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 8560181044298291658772) (lf 7852564517) (lf 7852564517)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 7822284265248361283614) (lf 12416508041) (lf 12416508041)) (node (lf 14430052551) (lf 1130537656955863062) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 1153011674626949142) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 864780749256523806) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 9371810776238875213870) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1130517868027969592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385142991847472) (lf 9076734923155465437220) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12013723795) (lf 918839882200670272) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8265096218100487585864) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 1108015261108060268) (lf 14430134471) (lf 14430134471)) (node (lf 1711431637323710524) (lf 1153051260133146692) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 846763051944411276) (lf 7895990175650529263644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 1130537656284774412) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 8707908114877520871436) (lf 8523603999) (lf 8523603999)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 8265105202209998159902) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532526851584983048) (lf 1130537657895387172) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908967) (lf 8707745990788493377558) (lf 1908967) (lf 1908967))) (node (node (lf 13758603405) (lf 1144001175226966046) (lf 13758603405) (lf 13758603405)) (node (lf 11879702701) (lf 7896026217641687826484) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074081079438) (lf 1044942876092203076) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662517) (lf 1153029268558086192) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 918844288233209928) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 1130485978969063432) (lf 12416639157) (lf 12416639157)) (node (lf 1745097) (lf 8707529810309797806088) (lf 1745097) (lf 1745097)) (node (lf 17248821441) (lf 8781713156148537688168) (lf 17248821441) (lf 17248821441))) (node (node (lf 794655) (lf 7896071240443822080028) (lf 794655) (lf 794655)) (node (lf 12953575599) (lf 1044920335231418382) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 8707745986390446866446) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 783715955829489692) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 7527136367765052981292) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399305) (lf 1071947981182058534) (lf 14027399305) (lf 14027399305)) (node (lf 130307900154029) (lf 1153052356557783062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 1008913530458210348) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 7379562420672666271798) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 1130533262130511942) (lf 15101206733) (lf 15101206733)) (node (lf 16577781975) (lf 8560172056890246201400) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488007) (lf 1144030862041055299) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 1130517864806744072) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1153022668803866632) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 10773348927598900822020) (lf 7084324430306089467934) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 882790749048438804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 7231952420594004721684) (lf 1925283) (lf 1925283)) (lf 3375445))) (node (node (node (lf 13355901063) (lf 954848888547205148) (lf 13355901063) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 7527082325669036064814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 1062946276330831899) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 7231952429390097743908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879424137) (lf 954862087988478004) (lf 11879424137) (lf 11879424137)) (node (lf 134702322458773) (lf 7822320312737077985344) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 1130538760359821392) (lf 14295916693) (lf 14295916693)) (node (lf 17248985321) (lf 9076861034940148318264) (lf 17248985321) (lf 17248985321))) (node (node (lf 466965) (lf 7895918118056491204636) (lf 466965) (lf 466965)) (node (lf 2056363) (lf 738675560435449868) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 8781713103371979554824) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 10847144912192639614982) (lf 6715425577628246376478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 1130494776001740822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8707908119275567382548) (lf 15638241477) (lf 15638241477)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 15503515783) (lf 7896017198347805163550) (lf 15503515783) (lf 15503515783)) (node (lf 125908377247941) (lf 1130511268676403222) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1153052356423565332) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122439) (lf 1008913529384468508) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 7379517380278345973806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 1098975073886666779) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976913) (lf 8781478931584518651940) (lf 7449976913) (lf 7449976913))) (node (node (lf 114358739894408) (lf 1008913530995081268) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857884217955877012) (lf 7896125303430559924288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 1130534363923857512) (lf 14295802005) (lf 14295802005)) (node (lf 2105577) (lf 8707755023276515573828) (lf 2105577) (lf 2105577))) (node (node (lf 253979) (lf 6715389547731715719196) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 882790748511567884) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 7822320294045380313118) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453701) (lf 792723704772952100) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 6789194535126662774806) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 900827138461597726) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010555477762724118670) (lf 7896125293534955274286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1071957876786708536) (lf 14966988999) (lf 14966988999)) (node (lf 16577896691) (lf 9076861023945032040484) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941843) (lf 963875884313002048) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925142) (lf 9371909871923351961676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430036119) (lf 1108016360619688046) (lf 14430036119) (lf 14430036119)) (node (lf 14093884494345342271550) (lf 1153035867104346182) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 747682759824424974) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 6124994650483552600078) (lf 17114587351) (lf 17114587351)) (lf 3277113))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 7895990184446622285868) (lf 7181017131) (lf 7181017131)) (node (lf 14027399367) (lf 1130504672680280102) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 8707754997987748134934) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 864785697394393132) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 7896071253637961613364) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 1130534361507938372) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975031351) (lf 8781587024572645507120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957683957892) (lf 1144024269602144328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 792718755695558664) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 8559964864919107715080) (lf 761883) (lf 761883)) (node (lf 3219847) (lf 9076897092324469669996) (lf 3219847) (lf 3219847))) (node (node (lf 794689) (lf 8265042150715703230492) (lf 794689) (lf 794689)) (node (lf 17114325175) (lf 1130534357884059662) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 7674521155976508391444) (lf 1892581) (lf 1892581)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 819740898585133084) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 7896107278036934131756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 140754334040102) (lf 13758980235) (lf 13758980235)) (node (lf 130307833036972) (lf 8560036937906308562980) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671480971) (lf 918829986596020270) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864371) (lf 7822320307239519846454) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 1107994370387132486) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 8560181064089500958776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851410) (lf 1144037461594194016) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548459) (lf 1071941932593037320) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 9076680864566774104072) (lf 2056403) (lf 2056403)) (lf 3162383)) (node (node (lf 15369412773) (lf 8264916051025648255006) (lf 15369412773) (lf 15369412773)) (node (lf 581699) (lf 1130517865612050452) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 8781478922788425629716) (lf 7315726437) (lf 7315726437)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 7379517371482252951582) (lf 11879637157) (lf 11879637157)) (node (lf 8412634141899923931268) (lf 1130517865746268182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7231862349700968775702) (lf 1892455) (lf 1892455))) (node (node (lf 1646729) (lf 774706001822973982) (lf 1646729) (lf 1646729)) (node (lf 61026184060967) (lf 8264961095818015064110) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 1130538758212337712) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 7674737337554715590692) (lf 7449747505) (lf 7449747505))) (node (node (lf 114361021595784) (lf 954863182198366262) (lf 114361021595784) (lf 114361021595784)) (node (lf 31339772698647) (lf 8265096213702441074752) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1130538761970434152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 8707800059272789360708) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 936833944040112140) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 6789140486433576091660) (lf 14832738461) (lf 14832738461)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 7822338308443889827870) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 891802896575283236) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 7231952421693516349462) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 954849988058832926) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 8265096203806836424750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 140749837656120) (lf 16040730767) (lf 16040730767)) (node (lf 2007157) (lf 8707800042780114944038) (lf 2007157) (lf 2007157))) (node (node (lf 3556941829) (lf 1008911876090257472) (lf 3556941829) (lf 3556941829)) (node (lf 1515577) (lf 9371954913417183887446) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130538762775740532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 1153052359779008582) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999886538786652302) (lf 7379517370382741323804) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 1130504671069667342) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 6493992582353198022670) (lf 17114587295) (lf 17114587295)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 107214463729699) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 7822230229749414133804) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 1130512369261789222) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 8781587010278994346006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215988393071165446) (lf 918828892922937388) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1581233) (lf 9371846808334429126708) (lf 1581233) (lf 1581233)) (node (lf 1513262256791060552) (lf 140750642962500) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798700558169410289718) (lf 1153049059767681072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838725143) (lf 1008918477656555596) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 882780298318929928) (lf 516157) (lf 516157)) (node (lf 680011) (lf 8707655911099364409352) (lf 680011) (lf 680011)) (lf 3449251)) (node (node (lf 1351843) (lf 8265060165114212745244) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1130485979774369812) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 6789140490831622602772) (lf 1876131) (lf 1876131)) (lf 3457353))) (node (node (node (lf 10134560903) (lf 900809546141335580) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 7896125292435443646508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1130511270421233712) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 7305703376888051138596) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745353871) (lf 1008913530592428078) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 7896125297933001785398) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1044949473161969744) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8707800052675719594040) (lf 2023669) (lf 2023669))) (node (node (lf 188437) (lf 6420178592157042720796) (lf 188437) (lf 188437)) (node (lf 1564843) (lf 1107970729612066824) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 9076689871766028861448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077)) (node (node (lf 8412526040113556504708) (lf 7084333437505344225310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1130533258775068692) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8707745989688981749780) (lf 7315693637) (lf 7315693637)) (lf 3539287)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 9371765731446508404766) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504451858498) (lf 1130533258909286422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 8707601875600417259542) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 810734798842003486) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 7822284274044454305838) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1130511270958104632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 8707800041680603316260) (lf 7047094321) (lf 7047094321))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 9371954901322555981888) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 1099008061853302892) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 208914994790460) (lf 8781713136357328388164) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1946329101) (lf 7084333436405832597532) (lf 1946329101) (lf 1946329101)) (node (lf 499741) (lf 1062934733606715404) (lf 499741) (lf 499741)) (node (lf 6510338079) (lf 8707745985290935238668) (lf 6510338079) (lf 6510338079)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 7896161313535881281566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 1062939682415673380) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7305793441184017317910) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988677) (lf 1008893184392585246) (lf 11610988677) (lf 11610988677)) (node (lf 4362477615) (lf 9371954891426951331886) (lf 4362477615) (lf 4362477615)) (node (lf 16040845455) (lf 1130512371275055172) (lf 16040845455) (lf 16040845455)) (node (lf 7852433461) (lf 8707691961886615994416) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670547) (lf 1144019866924638272) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 698139315229851656) (lf 4362543157) (lf 4362543157)) (node (lf 1843415) (lf 7305577260705321746440) (lf 1843415) (lf 1843415)) (node (lf 17249067233) (lf 9003074071839315427408) (lf 17249067233) (lf 17249067233))) (node (node (lf 4362330141) (lf 7379562406379015110684) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 1130512367651176462) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 7674584203072756809742) (lf 15101305041) (lf 15101305041)) (lf 3522881))) (node (node (node (lf 1105927) (lf 878288799225069596) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 1130531060959739942) (lf 114912455598217) (lf 114912455598217)) (node (lf 892973) (lf 8781713111068560949270) (lf 892973) (lf 892973))) (node (node (lf 11745222795) (lf 963864889196724268) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 1044943975603830854) (lf 1712329) (lf 1712329)) (node (lf 17114783975) (lf 1153052358302613552) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985488019) (lf 963886874261880899) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 891797947497889800) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 7674674271766769500168) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 792718756500865044) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 8781388850795878055956) (lf 1892515) (lf 1892515)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 918820090991370268) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 8265096202707324796972) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130517867491098672) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 8781442902787499622436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879440521) (lf 900818892459933748) (lf 11879440521) (lf 11879440521)) (node (lf 99517816152213) (lf 8265105215404137693238) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509879316) (lf 1071971070926241872) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023657) (lf 8781695115361749106744) (lf 2023657) (lf 2023657))) (node (node (lf 466967) (lf 7379409283991684235292) (lf 466967) (lf 466967)) (node (lf 1466523) (lf 698136016963354636) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 9076734907762302648328) (lf 794717) (lf 794717)) (lf 3178789)) (node (node (lf 10846928735012479320070) (lf 7895990176750040891422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 1130538756333289492) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 8707754996888236507156) (lf 6778560549) (lf 6778560549)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 15637880999) (lf 7896071241543333707806) (lf 15637880999) (lf 15637880999)) (node (lf 15503909063) (lf 1130538756467507222) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 6494001593950499291158) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 864777994370547742) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221927) (lf 7896107279136445759534) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1044936279022436408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657384043480219696) (lf 1153035864822644772) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14161207443) (lf 918841539252813888) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9371954905720602493000) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 1130538762238869612) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 1153052359644790852) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 8264925057125391384604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 140754333827084) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 9076861010750892507148) (lf 1843423) (lf 1843423)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230536) (lf 9371909846634584522782) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455614661) (lf 140754334023716) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 8781532967083465801750) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758734477) (lf 783720904101576748) (lf 13758734477) (lf 13758734477)) (node (lf 106114751783085) (lf 8264961099116549947444) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159822) (lf 1130531062973005892) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443547829) (lf 8707755012281399296048) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733704834072708) (lf 963880277192015939) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 738675560167014408) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 6124994647185017716744) (lf 1843401) (lf 1843401)) (node (lf 141304291655872) (lf 9076861061328427384936) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6510092319) (lf 8265006121918684200988) (lf 6510092319) (lf 6510092319)) (node (lf 12953575583) (lf 1130531059349127182) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 8707754993589701623822) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 783712101566103580) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 7896071249239915102252) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 1130534359494672422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 6494001601647080685604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171591) (lf 1144008871808360492) (lf 1171591) (lf 1171591)) (node (lf 16308920467) (lf 7527136373262611120182) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 1071965573368102982) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8707746009480191049784) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532423) (lf 1008923970718318659) (lf 118208171532423) (lf 118208171532423)) (node (lf 417819) (lf 1044920334828765192) (lf 417819) (lf 417819)) (node (lf 1827019) (lf 7305793433487435923464) (lf 1827019) (lf 1827019)) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 7379472335485979164702) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 1130511268542185492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 7305739396888977145876) (lf 1990851) (lf 1990851)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 7896017207143898185774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 1062946279485440048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 7305739405685070168100) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026907785) (lf 954870335466537012) (lf 14026907785) (lf 14026907785)) (node (lf 6936804533563976614036) (lf 7896107289032050409536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 140754334384208) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 1153051259327840312) (lf 2105589) (lf 2105589))) (node (node (lf 3825377289) (lf 8264852999531353325596) (lf 3825377289) (lf 3825377289)) (node (lf 2056347) (lf 747682759690207244) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 9003074032256896827400) (lf 761933) (lf 761933)) (lf 3309861)) (node (node (lf 12282355879) (lf 7084360459103108497438) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 792718756635082774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 8781713109969049321492) (lf 15638241445) (lf 15638241445)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 8264952079822667284510) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 891797948437413910) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 6125057705276382412822) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122437) (lf 1144003926019784732) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 7527091332868290822190) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1098975076504469552) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976881) (lf 7674728330355460833316) (lf 7449976881) (lf 7449976881))) (node (node (lf 936845489046913160) (lf 864791194952532022) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 9002857885867424645268) (lf 8265060184905422045248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 1099005862830047336) (lf 16443416725) (lf 16443416725)) (node (lf 2105529) (lf 9076689904751377694788) (lf 2105529) (lf 2105529))) (node (node (lf 221203) (lf 7084324429206577840156) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 891789696731144204) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 7231799293808627335180) (lf 15101304989) (lf 15101304989)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 7896107270340352737310) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 1130500274499485732) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 8707655918795945803798) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 918823944785068062) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 8265060175009817395246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130534360702631992) (lf 16040730823) (lf 16040730823)) (node (lf 16577880275) (lf 1153051257985663012) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 963875879145463872) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 9371954907919625748556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650839) (lf 1130538762373087342) (lf 16577650839) (lf 16577650839)) (node (lf 141304358953199) (lf 8707908146763358076998) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080563215) (lf 7822230220953321111580) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 1130494775464869902) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 6493929531958414721038) (lf 14967038111) (lf 14967038111)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 8264925065921484406828) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 882796796832153638) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1153030366324899862) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 864785690951942188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 8265006135112823734324) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 1098986071620747332) (lf 5436448841) (lf 5436448841)) (node (lf 65427854778423) (lf 1153035865627951152) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 954862087519248516) (lf 954875282128011340) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 1130500272620437512) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 8707538817509052563464) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 1153056760375722092) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 9371846795140289593372) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1130537656418992142) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 8707538824106122330132) (lf 1925349) (lf 1925349)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 864780749122306076) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 8265042159511796252716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1925323) (lf 828759098861748272) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 8781397866791225835556) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222795) (lf 918841538044854318) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 7896107283534492270646) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130538759688732742) (lf 14430134419) (lf 14430134419)) (node (lf 9372058511608756486326) (lf 8707755016679445807160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 1144037459110920259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548443) (lf 1130534357481406472) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1153029265873731592) (lf 1728667) (lf 1728667)) (lf 3244303)) (node (node (lf 15369281669) (lf 9371720695450234617886) (lf 15369281669) (lf 15369281669)) (node (lf 614467) (lf 1044920335634071572) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 7305793440084505690132) (lf 7852597349) (lf 7852597349)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 7527091324072197799966) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 1044920335768289302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 7305649325995941199894) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 878296495940796446) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 9371765740242601426990) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 140749300785200) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726417) (lf 8560181053094384680996) (lf 7315726417) (lf 7315726417))) (node (node (lf 1204243) (lf 963877534855512118) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 9371900858127027437632) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 140754334580840) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 9076734940747651481668) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 8264916049926136627228) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 1130517865075179532) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 15637881009) (lf 7896125284738862252062) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 1130512369127571492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 7674674279463350894614) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 954870333990141982) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 9371900848231422787630) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 140754334187576) (lf 16040681671) (lf 16040681671)) (node (lf 7852679253) (lf 8707908129171172032550) (lf 7852679253) (lf 7852679253))) (node (node (lf 5704687637) (lf 1008913531800387648) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 698134917183275016) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150857) (lf 140753864188020) (lf 14430150857) (lf 14430150857)) (node (lf 9445881521099733975230) (lf 8707908152260916215888) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459926) (lf 7527091322972686172188) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 882790748645785614) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 6789140487533087719438) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 123156241842243) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 8264952087519248678956) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 936839992360697894) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1153035863883120662) (lf 1941613) (lf 1941613))) (node (node (lf 1215997189164187654) (lf 918828887084392492) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 140754334285892) (lf 14027432137) (lf 14027432137)) (node (lf 17114783987) (lf 8781713125362212110384) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838921751) (lf 1008918473160097859) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 882790748243132424) (lf 499763) (lf 499763)) (node (lf 12765570287955020955674) (lf 1153018270757289992) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3482023)) (node (node (lf 1368227) (lf 9371864809538799108124) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 738675560972320788) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 7305649324896429572116) (lf 1925351) (lf 1925351)) (lf 3375437))) (node (node (node (lf 11208302727) (lf 900805692213452828) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 8265060173910305767468) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 891809493645049904) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 7674638258362913259556) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722761) (lf 819754099167117364) (lf 9597722761) (lf 9597722761)) (node (lf 64324987297813) (lf 8265060179407863906358) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1130531063778312272) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001705) (lf 8781587028970692018232) (lf 17249001705) (lf 17249001705))) (node (node (lf 1543675913) (lf 6641539521041959993372) (lf 1543675913) (lf 1543675913)) (node (lf 1564827) (lf 1130538755527983112) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1153030365385375752) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 1368103) (lf 7379481342685233922078) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1071941933398343700) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 9076680871163843870740) (lf 7315693605) (lf 7315693605)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 7379562407478526738462) (lf 11879637129) (lf 11879637129)) (node (lf 12027736542807803314182) (lf 1071941933532561430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 8781388851895389683734) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 819741998096760862) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 7896071250339426730030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 891813891691561016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479536) (lf 8781587017975575740452) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8265060189303468556360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1130537662727225452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914994659388) (lf 9003074065242245660740) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 85837127663780156267462668) (lf 7527055294175667142684) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 1071941932861472780) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 8707754992490189996044) (lf 8523604055) (lf 8523604055)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230564) (lf 8265096195010743402526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 1071946881670430756) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7674728322658879438870) (lf 1908841) (lf 1908841))) (node (node (lf 13758472325) (lf 1008913529518686238) (lf 13758472325) (lf 13758472325)) (node (lf 4362477613) (lf 7084369478396991160372) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159878) (lf 936856485035114564) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13724904574675183108148) (lf 1153022671488221232) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 1144021520621748288) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937331252) (lf 1130484879457419272) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1761481) (lf 7674512142180183867400) (lf 1761481) (lf 1761481)) (node (lf 17249067201) (lf 9076861048134287851600) (lf 17249067201) (lf 17249067201))) (node (node (lf 6509813789) (lf 7527136358968959959068) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 936833944174329870) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 8560027918612425900046) (lf 17248821469) (lf 17248821469)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 1062940781927301158) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 9076861016248450646038) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171595) (lf 1008900885470511148) (lf 1171595) (lf 1171595)) (node (lf 16308936883) (lf 8265105214304626065460) (lf 16308936883) (lf 16308936883)) (node (lf 1843409) (lf 1130531063107223622) (lf 1843409) (lf 1843409)) (node (lf 17114783959) (lf 7305793459875714990136) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 1008922871206674499) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 1130512367248523272) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 8560117987306438590472) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 29140078338053) (lf 6420241643651337650206) (lf 29140078338053) (lf 29140078338053)) (node (lf 869299194305118384) (lf 1130500273425743892) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 1153011674492731412) (lf 1990891) (lf 1990891)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 918841536836894748) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 9371954890327439704108) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 1044931880975925296) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 9076590807967389319204) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026924169) (lf 900827139937992756) (lf 14026924169) (lf 14026924169)) (node (lf 101716973625493) (lf 9371954895824997842998) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 1130534362313244752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577798329) (lf 1153049060304551992) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825393673) (lf 7526983236581629083676) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 698139315498287116) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1153035862943596552) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 10847144912193109418018) (lf 8264925058224903012382) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 55531042086981) (lf 140747891441684) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 8560226080294565445652) (lf 15906709733) (lf 15906709733)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (node (lf 15637733513) (lf 8265006123018195828766) (lf 15637733513) (lf 15637733513)) (node (lf 14430036103) (lf 140754333909014) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 7305658333195195957270) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932933) (lf 878307491057238046) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458762415) (lf 8265042160611307880494) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 1130531062167699512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 8707908128071660404772) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 954868685058244672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 7896161338824648720460) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038151) (lf 140753326931995) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884563640382) (lf 8560226107782356140102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990895282651873428) (lf 9371729701549977747484) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 698140415144149006) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1153051256375050252) (lf 17114603743) (lf 17114603743)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432214152) (lf 9371954882630858309662) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490512069) (lf 792724797103849499) (lf 13490512069) (lf 13490512069)) (node (lf 1908965) (lf 1153029266813255702) (lf 1908965) (lf 1908965))) (node (node (lf 95118293049477) (lf 878297596391964716) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 7379562419573154644020) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065127054) (lf 1062957274601717828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443416757) (lf 1153030368069730352) (lf 16443416757) (lf 16443416757))) (node (node (lf 954848892909928580) (lf 963880284506996808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 1130493675550572552) (lf 12953526455) (lf 12953526455)) (node (lf 123159665344712) (lf 7231799291609604079624) (lf 123159665344712) (lf 123159665344712)) (node (lf 3162371) (lf 1153051262549065832) (lf 3162371) (lf 3162371))) (node (node (lf 532509) (lf 9371810766343270563868) (lf 532509) (lf 532509)) (node (lf 17114341567) (lf 1062934733740933134) (lf 17114341567) (lf 17114341567)) (node (lf 827459) (lf 8707908115977032499214) (lf 827459) (lf 827459)) (lf 3342661))) (node (node (node (lf 1543626759) (lf 878297595318222876) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1130537658029604902) (lf 7181279307) (lf 7181279307)) (node (lf 130307833233612) (lf 6789149506826970382372) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11745353871) (lf 864786796906020910) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 7896071254737473241142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1130534361642156102) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 9076680890955053170744) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 1008923977362178134) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 1130531058946473992) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 12148121765) (lf 7527046288075924013086) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 891797948303196180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990819) (lf 7674674278363839266836) (lf 1990819) (lf 1990819)) (lf 3424597))) (node (node (node (lf 1122313) (lf 963856087936163868) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 8264952088618760306734) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 1130533260654116912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 7674674287159932289060) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202701) (lf 963869282075697204) (lf 14027202701) (lf 14027202701)) (node (lf 9002857885867424759972) (lf 8265042170506912530496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 1062977065811017832) (lf 14832804037) (lf 14832804037)) (node (lf 17248985273) (lf 1153052358839484472) (lf 17248985273) (lf 17248985273))) (node (node (lf 466953) (lf 9371657643955939688476) (lf 466953) (lf 466953)) (node (lf 9224227824150015983770) (lf 792718755963994124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 9076861008551869251592) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 11745419399) (lf 7379508364282998194206) (lf 11745419399) (lf 11745419399)) (node (lf 117111747322053) (lf 1130500273559961622) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 9003074038853966594068) (lf 16443613413) (lf 16443613413)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 9371756724247253647390) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 1130512368188047382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 6493992586751244533782) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 1144000075715338268) (lf 13490004101) (lf 13490004101)) (node (lf 26941189349415) (lf 7822239238048180518958) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 1130537658700693552) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944145) (lf 8560172045895129923620) (lf 7449944145) (lf 7449944145))) (node (node (lf 114361021612172) (lf 864791188510081078) (lf 114361021612172) (lf 114361021612172)) (node (lf 1499191) (lf 9371864829330008408128) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1130537662458789992) (lf 121510330671253) (lf 121510330671253)) (node (lf 1908921) (lf 1153030369411907652) (lf 1908921) (lf 1908921))) (node (node (lf 221195) (lf 7527046286976412385308) (lf 221195) (lf 221195)) (node (lf 532541) (lf 891797947766325260) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 7305586270103599759372) (lf 14832804045) (lf 14832804045)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 8265042151815214858270) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 1130504672546062372) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8781442895090918227990) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537246859) (lf 918821190502998046) (lf 10537246859) (lf 10537246859)) (node (lf 8781442908838841073806) (lf 9371864819434403758126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1130537659237564472) (lf 14027382927) (lf 14027382927)) (node (lf 16577880243) (lf 8707745999584586399782) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007381) (lf 963877535526600768) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 8265105231896812109908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 140753461534830) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887647) (lf 9076861042636729712710) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86441664369572064459407374) (lf 8264952078723155656732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 792718756098211854) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 8781325797102559870990) (lf 2089183) (lf 2089183)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 7084360466799689891884) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 1130511269750145062) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 8560226081394077073430) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 878307491996762156) (lf 1171471) (lf 1171471)) (node (lf 1450157) (lf 9371810779537410097204) (lf 1450157) (lf 1450157)) (node (lf 6510223437) (lf 1130537660042870852) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 8707908134668730171440) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1237015) (lf 954875276826345539) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 828747552714588168) (lf 1515701) (lf 1515701)) (node (lf 778315) (lf 7674584199774221926408) (lf 778315) (lf 778315)) (lf 3318163)) (node (node (lf 303139) (lf 7822338307344378200092) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1130538755930636302) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 6125057704176870785044) (lf 1990885) (lf 1990885)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 864776894858919964) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 9371846803936382615596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 1130504673351368752) (lf 1663115) (lf 1663115)) (node (lf 130307430383788) (lf 6789194542823244169252) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10671480967) (lf 1008901984982138926) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 8265042165009354391606) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 140750777180230) (lf 16309182611) (lf 16309182611)) (node (lf 17249001717) (lf 1153030368606601272) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870386419851398) (lf 1144037463741677664) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056381) (lf 1098963530357309448) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 7674737322161552801800) (lf 2056395) (lf 2056395)) (lf 3391763)) (node (node (lf 99517413499013) (lf 6641611579735509680158) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1130531059751780372) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 7674728321559367811092) (lf 7047258181) (lf 7047258181)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 7896026205547059920926) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 1130531059885998102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 7674584207470803320854) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 783715955963707422) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 7379562416274619760686) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 140754334122032) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 8707755005684329529380) (lf 7315726385) (lf 7315726385))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 8265105220901695832128) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1071986464089030764) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1153035866970128452) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 9371720694350722990108) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 1044920335097200652) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 7674584201973245181964) (lf 6510338135) (lf 6510338135)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 15637815433) (lf 8265060166213724373022) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874309) (lf 1044925283906158628) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 8707691947592964833302) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 963857187447791646) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416622125) (lf 8265105211006091182126) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 891820483057057819) (lf 16040681615) (lf 16040681615)) (node (lf 7852679221) (lf 9076861025044543668262) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801187861) (lf 1144019866924613667) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 698136016694919176) (lf 3825655861) (lf 3825655861)) (node (lf 1761493) (lf 140754334679156) (lf 1761493) (lf 1761493)) (node (lf 9445881521099197104318) (lf 8781695128555888640080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581552459918) (lf 7896026204447548293148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 1130511268139532302) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 7231862345302922264590) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 734173611149213724) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 7084369473998944649260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 1130517866820010022) (lf 14027399365) (lf 14027399365)) (node (lf 7315742765) (lf 8707908120375079010326) (lf 7315742765) (lf 7315742765))) (node (node (lf 1215997190170861574) (lf 918841537910636588) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3691421747) (lf 8265060178308352278580) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 936857584546742342) (lf 15101206733) (lf 15101206733)) (node (lf 16577880279) (lf 9076861030542101807152) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650327059) (lf 1008918479804039244) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 1130511267736879112) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 7231952413996934955016) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 1400995) (lf 8265096193911231774748) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 1130493676355878932) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 7674584206371291693076) (lf 1990887) (lf 1990887)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 900827138327379996) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511117) (lf 9371864818334892130348) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 1130512369932877872) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523735087) (lf 8560081973902582349860) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879440525) (lf 864790095440904244) (lf 11879440525) (lf 11879440525)) (node (lf 93089501971846011145191444) (lf 9371864823832450269238) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879364) (lf 1062963871671484496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105591) (lf 1153035866164822072) (lf 2105591) (lf 2105591))) (node (node (lf 3825393685) (lf 6715326497336932417564) (lf 3825393685) (lf 3825393685)) (node (lf 2056383) (lf 140747891343368) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 30239724199943) (lf 7527055295275178770462) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 7674737328758622568468) (lf 7852564549) (lf 7852564549)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 15637815463) (lf 7527136360068471586846) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 1130534358420930582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 9076536757075279380502) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 864777994168983582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 8265006131814288850990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 1130512370469748792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260282928) (lf 9002947946860493013028) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14161191059) (lf 918839888039215168) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9371864833728054919240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 1108015258624950299) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208914457788476) (lf 9076861041537218084932) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 121506572181645) (lf 7822203199355556839452) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1130534357749841932) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 8707800028486463782924) (lf 6376054815) (lf 6376054815)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881714614408) (lf 9371900839435329765406) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101424440460528091144) (lf 1130534359360454692) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1621353597059760200) (lf 8560172038198548529174) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11611119757) (lf 1144003926154002462) (lf 11611119757) (lf 11611119757)) (node (lf 1369129474381430828) (lf 7379517383576880857140) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 999913480043151502) (lf 1130517868833275972) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662549) (lf 8707746005082144538672) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 918844286085726280) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 698140414741495816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 8559955857719852957704) (lf 1843413) (lf 1843413)) (node (lf 141304358772929) (lf 1153051260938453072) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 532511) (lf 7822284264148849655836) (lf 532511) (lf 532511)) (node (lf 12953575607) (lf 1130517865209397262) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 8781388847497343172622) (lf 17248821457) (lf 17248821457)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 878296495806578716) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 7379562415175108132908) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 1130533259983028262) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 1153051257046138902) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480967) (lf 1008900880973979692) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 9371954894725486215220) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 1062958374113345606) (lf 14027432137) (lf 14027432137)) (node (lf 17114783927) (lf 7674728341350577111096) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 1008922877850550356) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 936833943771676680) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 8707691939896383438856) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 10773348923200854310916) (lf 6641602572536254922782) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 1130504671472320532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925315) (lf 8707655917696434176020) (lf 1925315) (lf 1925315)) (lf 3178833))) (node (node (node (lf 11208417415) (lf 954852741669879836) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 7084360467899201519662) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130531061630828592) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1153018272636338212) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202703) (lf 918833290969448500) (lf 14027202703) (lf 14027202703)) (node (lf 134702591025317) (lf 7527172407557188288576) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 1130537660848177232) (lf 14295916741) (lf 14295916741)) (node (lf 2023609) (lf 8781713129760258621496) (lf 2023609) (lf 2023609))) (node (node (lf 172041) (lf 7822131141761518780444) (lf 172041) (lf 172041)) (node (lf 1400987) (lf 698140415009931276) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 8707908112678497615880) (lf 761941) (lf 761941)) (lf 3227941)) (node (node (lf 10847144907794593103878) (lf 9371729702649489375262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412128261) (lf 140754333892628) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 8707800032884510294036) (lf 16443580645) (lf 16443580645)) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3162487) (lf 1597579) (lf 1597579)) (node (lf 12416589989) (lf 9371810767442782191646) (lf 12416589989) (lf 12416589989)) (node (lf 8486466154191170060422) (lf 747687708499165220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 8707610882799672016918) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 900809546275553310) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 9371846805035894243374) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415751) (lf 1062950677531951160) (lf 14027415751) (lf 14027415751)) (node (lf 7852679219) (lf 8781695104366632828964) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 954868679756505152) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8265096220299510841420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038103) (lf 140754334613612) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563509310) (lf 8707800060372300988486) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990895282651873420) (lf 6715425576528734748700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1130485979371716622) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 6051198666989325418510) (lf 15101321375) (lf 15101321375)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 6715398563727063498796) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 792724804284579878) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908937) (lf 7674737329858134196246) (lf 1908937) (lf 1908937))) (node (node (lf 112710479093893) (lf 810742501865848876) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 7527136372163099492404) (lf 12953460911) (lf 12953460911)) (node (lf 1071978770662473870) (lf 1130533261996294212) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1103514964915290292) (lf 8560226095687728234544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087519248530) (lf 1008916280780783688) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526455) (lf 747682759421771784) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 7305586267904576503816) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 9076870070726705397868) (lf 3187075) (lf 3187075))) (node (node (lf 794653) (lf 7527172387765978988572) (lf 794653) (lf 794653)) (node (lf 12819292335) (lf 1130533258372415502) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 9076861011850404134926) (lf 843843) (lf 843843)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 810737553593761820) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 9371810775139363586092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996939) (lf 1107976778201088038) (lf 5167996939) (lf 5167996939)) (node (lf 130307833233580) (lf 7305658340891777351716) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1302671) (lf 878307492130979886) (lf 1302671) (lf 1302671)) (node (lf 1482805) (lf 8265006136212335362102) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1098987171132375110) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421687) (lf 1153029269094957112) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819742003734659206) (lf 1144031961552699459) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564861) (lf 1062934733338279944) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 8560172030501967134728) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 11611185285) (lf 7822194193255813709854) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620096901296) (lf 1130512368053829652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8929278100447367282850) (lf 8560117993903508357140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749))) (node (node (node (lf 4899020807) (lf 1008895937198424092) (lf 4899020807) (lf 4899020807)) (node (lf 8707709976289488486540) (lf 9371756733043346669614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1071953478740197424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 8560118002699601379364) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14027202697) (lf 1008905283517022260) (lf 14027202697) (lf 14027202697)) (node (lf 9002857885867424759956) (lf 9371846814931498893376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 1130533264412213352) (lf 14832803989) (lf 14832803989)) (node (lf 2007273) (lf 7674737355146901635140) (lf 2007273) (lf 2007273))) (node (node (lf 1269787) (lf 6420241642551826022428) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1130500272888872972) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 1153051256106614792) (lf 761885) (lf 761885)) (lf 3162407)) (node (node (lf 12282290311) (lf 7527082316872943042590) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 1130504671606538262) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 9076861015148939018260) (lf 15906676933) (lf 15906676933)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p30838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c80d869d0d9620043c450b180ce406c83ed07d0f1142be1cb8278a15b0fa420650ab82f2373a7e0d08720360c1c7e08e98a153033482a87c2a14f16240cd50a586c60a8a851c30b03f14286247840ea1330fa40249098a12b140c28290951d09427e23084baa037072480d509d8c460fac2249052a13717442e98024a0eb0f8c189905d210e41d43e25099891e102a7e0c52502c918861f5862108923f0284bc615082942562f78e96a127016c20a48278d9a177a400c7ad104d1eee41688010b81149e29387ba903f20ac40f509182ee373a80dc61b2035423e3218660a11b0f8401783faa1070fa4841508b8c3a4072842c24d06f93ff625881088f733ff43dc4e91a10a3a42841c04d2105422630c901ca10f072430e81f8a10b1c0c74d508388aa1032840c28903ed41fe3e2907503ed41f63d687c7202541ee1e490798b5606b283bc80b0c6d09be281813c84cf09bc133837c9fd73fac3c450758fea1e1a839c73f0f6d41c62ea867e8a3f178c31b451b8a3e146c2b5506f8c6e41b67ef8806a0d70a2c0fb50698d1239b27f5c7ad0f8e1052351c3eb08823faa301c6a30c06177a833c1731cf9419630185011fd93d8e1f48f62a0c705c46a3506186263e5a82fc02d0052363a82ec6190a1e105a3abc7f50ead0c9e316806f083d0c961928369064d3f360e38fcc9f2f07247cb505b81be058a82cc1c9051207dc06490578f0641564118764a0a7148c20f5051801a002c0af504f801605827cbc61300c607e2182c6d50dae058a180c30506c20c02410c59b0b711b1e2e086c7100220b44104167878e3e5a0b1c167002a058a333c461096d198e089813a8b8b199c2e28662a09b098c825c8370f1f205c3c750498c2218da823c241052d411630381ea89f713ec2b550438c8619fa0d7c36506be167c0d7504181c60092104c3c1078a082281fc3bf063d40f60898160a077170c2e2867ea05b17fc24786669ddb3ba477686811dd5211642282968f1b40b43c650398bfe3e1a81bc61300ce40d631b90338e7e201a0ebc1c7006609740eb503182260502817c34705f93b0e2d0856a9d7f3b0476186811d7d40b641988409eef062c7bb856aa057153c2a984b4a0530d241ee47ab86ba1ed43d55027862e210c3cfc8290f3d40961f48603081e1624284819c9f330f147cc5001a002201a0cfc189033d408e1a483d4a043123c32e501f89be1aa280ec05b1ff1406e18681f8a0330ee41ea501780b600b47fc50158ea61cfe39f87bf0829404e30e841587c6105214ec29d0e5219fa808c55f096d403e1f18067082d20663bc880f103140361b2837704f1402e026813ca013073431585dea00f3d7c3a950058236146c27450038b3612da800c73f0f7e10527ffc0810eeb1dd47fec82d0ea93fee7af88068faf3f7c3eb4ff987c6105404087bf10561d4a7fbc43508522d527facca705ce2fc27f9c069096d3fc62778fef906a1f7641487dc9fdb0fa422b8feb80861032352c5df0e1a1a942b54fe9874a0f427f3c3870e253f962b9871087f30f841fc4fe387c6104a7f0c7731fbf20ac3df4fdd8aae15a424a4fdb838e075a7ecc9b3036e25ca7ebc06900de12da7eac0731fa701ec25b4fd187c2179c21783f89f9f118424a4fcd85ce17a401b81d89eab044c09e45418b560f2439743fd8b0e0ff424a44838e16168c371872c88fb0e4432b8716835b062c0d643df88fa150424141458af619447aa413f827e00340a243dd87be0d7c1ee4743809a10223a0c0090e861d027e5c70b0d9a1cb42ac86a89f933d4c3fb4f8385763e0a7e3c3c70e613f162fc84069f8717a40eb4fa787d63e9a7e0c521083d3efe2c384989f7b0b441904fbb809a05027dcc82b100d3ede08981648e631c2c39847a3901e1e8a7dac3e90396013c0124fb38ba2170c20784cd0819206e2c3856a8e8f3ebc31b45278e8e206a251c49f0946149c2b54fb197862f042b54faf9f5220227d6c607009e102a7d5c7f50f753ea641687749f4f148c221841e9f4b04541be477d8226012c17c81408e931d243be4097831e025a7d1c58308c2133c24a4fa1894e12941544f9f839a08227cec11302bd1dae2c2876a9f3704dc09980249f3316a40c580eb035d3e3e0c48f8e9f2f1c2c2d3867d0e5d3e560e6863104113e4e1cc83da8ebf208c3af4f8d83123e327c8c82d0f711f8e41f87e28fd320cc3c647e78ffe1fa23a5c74b0fcd3e3e2c58f8d8732067a7c5c7bb0fea1dea7a5c58b1e95001e00380010bce0fe431b8f898f7220b44044f878c86197a40ac8150d2d20f63cc88291069205641e883f10211d363a688149edf0e3c7b74f859ea620ba7c1c39707a93e0605f819e9eff073c0e8837c9efb091413f476990661da27bdcf6707a13de60ee839b04f13dde08d81ac9eeb0fb41f7856a9ee7136c28a4f718ca6098a7b7c57f1edb194c38b4f6b85a23da6122839b06f93d9e41887b09ecb067c0cd839d02813d8e301840c9ec31dcc7afc82b0efd3d7642487b387a21d463a887b2908b1c844228795902e1e523c8c83f0f213d6e08980249eb3062c0d74f5783c208e27aac6970e2e204c418c83310611dbe41f876e8ee31ffc3b84f53907e20f27a8c3431e9f0e541ea4f4d873609ea7a5c18901861dae1cf819e8e9f1d3c3b5419d831206727a4c64b06ee15aa7a3c4650969) (ReplayFast.packedGroup 6 0x7da6e4c68b1d3d360e0358283107e044c6c18dcd043a05e46e486931ba139a66d58e6f00c21a3430884151ce23f7c7e088071cd2179c8244e879baa10a42118e6f1d0e3f043488e9c9bab39ac3498e8c9b9b0cac11a870302f237526e3c59b0ccd360e035883f02260a0c1178215058e03e474b8e9902f2371c6cf8dd11b9a360c02f86131cc202343e187c720aa1e2406590a31e93068c18381629d4316a41e48f589d3305e46e884291b993a5e41f81130506107c2e185cd0c523a5c34686870cbe3a8274bc1791ba120fe0b08165078216a47ac48338c62107a416c623083d20ae02f9058905306247b248258c26433a40bc61520fd203e3878f4890070e447b8441387d2104a400c05521891ffe18688008ffb0164840460387d2180a3fac06720e91fce1f1905c8fe3019c85a47ef838e3f0a3dac58b1f01076e0e381da83b3071c0ec4195830206520d3c183034d07ce0e481f2882f0f8c20b41f7839207da0fac1c903e91e863da87a08edb1ed43b647d58ffe1ff23d6c7ff0fa91d663d687588e8b1fd43a247c58fea1f123b0c7f50ec11f4e40b87d28f97205c3e547c990521f223ccc8290f311d9e41987668e7b20cc39e4111906604423e7c8330f9d1e9e41f87a68f3b20fc3ce47ed901e20923aec82d0eb9002641580088b83200c2e0454d8fe215323d4c7f30a991e9e3f6854c8ecf1fbc2a6435d8f520d7239ec7a706b904463b3811080131cf400447458e8a002274ac5d50cbd3a460c490a69d17018484b4e8580ce421a193c3eb064d08260e682089cfb072c82245ed8e1a407a0ebc5ed03ad39b61f790049cc3019c809474387d21d0a707c3b91f05373e1f48fc49b6701e47d3476b83121daa08ec18d02391aa638686a8849f073c127472b8e161caa396c70b0e591cbe385872e833306240cc419b8312066a0d0c189034107ae0e581ea88130fa4204440f87d2103a325c70f0c95107e1f5841e85bb074416e44e987de13a20d5c18b035506a60c581a888170fa4205440787d2101a6c7c5a71f8d208e31690bc89070f0c24145418e1615023dfc07b1f291d961f48fac8827122c205440d86e20dac1904283904614343b28e8b081a019c73081cd00c236cc831828300d63a443df8413084a3a141f4804301aa009408982191d2e373a209c61107c641bc209482385061d94745840d00ce3984831806b00c236cc82d83191cfa037c81e90aa8ecb383c1f59063050601ac82982830a46383c3b28e7d20c60a0c03583eb083e18a474a8e91045641a23b2d0630506383c03583eb083e18a474a83271d3239843b28db320c63a443448ffa8ecb3a4402f829320361e0c41187650d1239b46c79062a0cf0d040b14ffb81e639b26c7c0f91b1d383e225906283f3184c0e48ffb03f10a0e707909920cd09f613e8363050542de2a984baa133418c10c8e0f1cc24264031840d1d22434c73690b71b6612c486050b79d22018c30981c9051242dc0fb50d38456418a84cd0671c1d42560708106a003183c7fd90609f73112c1f58521064d3a6e2a78553096d1dfe308877f1f724122206ce9b08193f062ff90989ed70efc7b5440d9d163a4473e8fc10842109474290ab20c6010c1f48e7d0a06103420485cb0bfe436486d4fc1a00239f47458fc1215540067488e8b20c639840e6806d200210842128e85043239f4855906300860fa4281840d081217fc86b90daa003434c6e78e911d1618441f190952001436e0b98e0ea1a739848698e9782f239f23dfd0631d2217942f38e9720ca3a123c4c7ad0f111dfe0e483e30efe1efc0fc8417060e14340b250d9807e01ac86bc1131eaa009405c858b08c612627e0d09520c63a443088637100e20ac3bf905f1c1e01ac0898fc0a12b418c74885e10bce425286ac46109313d1e3218f469fd718447f550d38432418a868c6112065433e80d8ffb9ff618da866c5e70c2240d2865c6ef07b91f063a087c0a1831a2474a4d8f819a02346c7509188c212d2829c63120a5418e74d90ca9d27140435f4d478ff21f6e41987da8a0f073411c44fb8a0e13ea406cd471d26203429181711c1d20368608e6d1a8e432c406805904263982406d0cb1d26351c74890631c1e433474c860f212201e47488fb7060e0c6473081c9101a07e2866ce9320c6383c03c90cb1a8e0c6c86743fb87c20fea406c7890f5a203431b85e50e023a5a865ce7d02fa351a851c1c903f1417e0e4861321453a4e74590cd1a8e016c86587c50fea202c749905f0101432e6a3805b21953a4e74890c320923a5c2f38e850a02012474950cda19a3a2a800d0012091433e7db9090a0ff072484b829320fd428630890149d270fa474886112092147c2f090a11d2543366a3805b0eb21eb43e390cb9d2243263088414a18f0394012506b839241aa862c61321010246048856aa187179482450c19d220ab431a823d1d371c1474d50bf8c8619727e3c67d1f8d20163c485c10f5a201284ec079213913e627c856aa17b0fac03c8529083d200602c8800a16f1e0c4118765216d12f6230856a897312e42ad84bca17717bc27686b48ec720ac3b150838bf2420a40ec7890d6a1eb440e4fc180ce3f0285cc59d0b7142de0d280cea107140c84147a5907e1e941ae5095a12a3fb474250818392420285ac30b210d41f6033907d210d42ce82b80cc9003)) (q (ReplayFast.packedGroup 6 0x121c8328f1705be146c1078ea28a37179c3a38ecf1d1a1212243c2df06561d1c7678f43041e3a8c18085f1043a3cec00084859cce3c9a000cea3043a3cec72d803f1a3634647468f170a06102400084291e6a136424284870a7a146c73140018c22412440488071f523f7c0004e8d8076109474681d89cb7108422584571e4e3c5c824803b1cb62022800c0bb092d3fee6df80f51cc93b0e1dc8f509d1b3ea440490489d0f137476145bd811a095c019805d038e043c0c980a10eb61d84004877b0b7a3f6a73fc2311e7539ee6cf87728003076400084149cf33cec733c6930d12399c79a4e7589163cd2739cf351e2e17e42094e658d263cd272fc39707aa38461b5827e8e8f38441158ef91cca397c6ff822f04423cec75186131f9a17a43a34e659cca03fc79a4e67894a3cfa732ce5f1bfe03cc6df822f0456088479d8ef91d463f3401b87770ebe03e46cd8193011a13140514e5f9cbe3c9c037844b04563be41178f3b01fe3cd43438f3f20ba148c731c1731ca9397e70880f31b7e03fc79a8061045e08ac11080831e763be475184290bd241bc72a81130efd397610b8f3a9cb73ea40ec4e198b5206b2067c30b019d385e1ce8e158b160672708c2151d5d13fe2f48636893b0c6427f87be892f125c2a9849c9c1b1874033828b1b99382e2a784b485430a843158f9e9c13044c820903c89ff07ec075816289f313fc27c4e0780c23a2c14690a89c0b044c7dd4dd5849a177a6e4c55f0ad212da6dbc411097136d62e6865c8faf0eec1ed44cb9cc21f5c2654db187860df26d7c5ff0cb936b61b1819e9b57018c82f4da98bce40026d0c8071b3f3f7c7304031811600c26c5c5e70c6d180e2c18492864f190c30140cf8bce07e2018c0cf043a0a0c01880cf064e086410a8d8a9b1b179431b4d8b8506362c0b986931cfd362e0b98e669b0700d47fd4327842a41fa067c031064e033c3838da102e636b2512c6f3064915862f783fa864f033c19380310ac208c45128e171b0608c472e4d8380c237448378e66944b08c47418e7b02e63832193c22f019f033c1938db51b561e263498282864f033c6da80310ac20a0c6d08da91b1636c411590a6821b140c85640cf819e1584018810d050641d40d28dd51b9628940a6907d1cc61a4c72d410d819e1584018828304560c9c6d780f91b9628940a68e5d20fa04340468d8c864f08ac7068e111c0a382403088171cc241f430e8e150f8e360c313878903ee0a143468e191c261c9482140cf850600c42b0806f20ba107c30590b51b3e08ac19380cf1cc61a1c73240cfa156017473a8e7306260a4c0d280ce9b3f01bc82e90b5064e0c946e581a5144a053450547838386289a2b0c0310ac236841418db71d061e0c8418d9f046205bc6d64db7a0b236d46c5c06f20ba36da2b0c561043a15840368215050620cc74381068ac30a0c0188dc91cbe08bc11881071c0e397472f822f046237240188e0b1cf6399c6c585609c170a0c0188dc91cbe08bc08381731c0d033e80280ce9c0f382c7038fc10d22384a737c55b0b71397e6e482831cbe00c473c901f045639bc85586130c3a3a3272fce5f0852398a80fc2831b92415c01881731cf139de1448e969b930a0c0189045045601bc416905d083e182c85a8e771b92396a73bc22b0e0a069480f8e76a08b01bc4169045046939760b98e5ca08b01bc416905d216a05cc82250b59c221a1c70a50ab834a407a853d06f1b59426638183dca12f0e640ce5087877606a270bc0611c2e381283fce110d26381a83ace0500be383470bcdd11c0d36be6c58daf0616385c6d7861300be428c3c387c51cc20694706506f861641f26dbc6871b6d41a6169811ca0c707340124e0b9c1a108c70550538b3e06aa7b1c5ff21a93d262848f629d0701bc4164e81985630b42b54e799c2210a47064e17834a38426e5c5a9035536be0d28e049b1706947044d8386160c3470b47c188e60fe23c1cdb1084636ba2b0c61d203d00c60358031001a20fa086c05f019641543c190a31d0a184c746403180d600c44168d83050608bc10e82311cba36b47338e7b0c3a0a2402f81f71ba21e0c21190551cf203340468d8b1f821a4474040319b0601ac141883f021a044c8298031020e15843e082191cfe1a4c73347c185061f046e586931b6939ae02f90c49cd3184c0fb4dcb9baa1a4c731861d203e3d2483e47c19cd239aa018c22b042a03e46d68e7f1b9639746c581c900be023401886871d06417473d83e30f82398282ec629083d414e035883f0236044c00d8d8305064114083856120a6086482bce7f085239ea829ce9b046a415c2cd9052a0b336d42148db09cdf39ac2148e6ea0af3a6c29e83410e02058c28585a91eb23f04333835f06d609ec0ce80c48ac320fc08d8113083e20cc2e18629046a15842cd84bb0aa6414e38285b88ac314f41a0870102c616a425d855308c21582822c22b1cfe10a473d841f0c521a1c741501f80be0a24809c1f720ae033a6e4c6931b91401682b81f29ff711cc7e84fc780c237426e6cdcd1cc13f162ff840a9f87044c41f4fad8c7a1bcc37f8fa78d52177a2b0c40b0a1515662ac8561096d3e5608687409f07029c0124f8187823dc62cf8f589ecb16141ce819e9d3f16140cd4e99811a0a4c74bc0cd20ae07da6e8ce610c3a0a246e6c7c70f12) (ReplayFast.packedGroup 6 0x11ac2458f2708423cd473087c3203a132c82a80030372032a051d0e51e76399c02687fd1e923d0c2f280011afa36fc046802900aa127428190ad0812181c2358ea301461d5483b8080814700046be80290eba3ea405181d903220b7c09f47fd8a3a3abc0008d7d21ca3cec3098dbf0842434c3a98f5f00aa428c3ab880b1caa1ff477c4e558a3a3abc3098e67009a0c2c72a8637022617842f485e51d463d0c17c850903d640d47a581428ffb147475780011afa36fc8728f3b0c26434c3a98f5f0ffa436476750e5a106399a871c4a50931399e0008d7d1bfe399c0bd8ef8a1bf1e9441787129e7f10cc6c54e679bfe1c1c79d8f3f1d9e14747578613000235f40158dbf00aa399c04090d98eae202c31b85e9043e3a8a822c60721b13cfe28e8eaf000235f40158dbf00aa127473587870eae02040b68435085a395479a8f270c5236ca28ec51d1e76411479f50c58b4a3d6279fc21b1df1399e0008d7d085a3cfc7934e658fca144228ece651e4e1474733506b80921022086c43d021939960008d7d0a3a3b3c216861120d63c5c86f802d00523a8c6cd90c50916399286fc611000235f486ec42d203941ae30880011afa10b483550c5800235f481a85031bfe00ac80e4f3f893a000479f8d7ca16717a473c50358c0e013c2074e5d8c92093a28ece5d093a36fc0008d7d0a3a40d483bc435085a3cd42528f26a06b00046be805504163a8c7a2c02d0101147628e820b1d453cfe21a8747894a3cd228ec0011afa00b43aa8fa904263be48538f430df63d1224ec51d093a36fa28ed0c51e7e1d1c79d86871e6a00046be805500b640d224ec7471e76147475185e9216612746cd8f3f0c1a00046be907721a700a402a80808a3b42cc79f87471e76183428e87571016434c6c58f16a1a73cfc3a38f3b0d0e3cd428e8757101642cc3068607009e113c85685011b1a3d0a862c51d0ea63f7c3a38f3b1e7e1a1c8698f348a3b147472a8f3f0e8e3cec0008d7d21ba016402d8eaf1e4e437c86250e18a4610f441950df8c6236ca86ed0b3000235f424e8d9b21b700a404050d9809e42b2869d0b31e7e1d1c79d860d094e105479350c190161d5c04050b3a166147472a50b3893a366c3a38f3b000235f421a8f35085a3c9c79f8db30c62129c7578dbf00b20a4c04690b321a5147600081711af9146628e85190ad512763a38f3b000235f424e8421086a10b42198f351e4e3c5c024848b219e10242e185031b6637fc0b68e54a16b11ac1fc449d8e8e3cec86c8ea30bd23cfc306849d216a41de3ab9076893b430479380011afa015c02c80551caa3abc6df817d1df2148c24e50b5a16a00040408d7ca1b343646df90c11e4e1d1c79d8f3f094e431286cd0db21b23b3a86dcf3f0e8e1a2479d50d9800235f402a90b5010200046be80550e8e3cec79f87531ebe082c75790d3852639a285ad0c11e4e00046be802f1e2e00b47518607219e42d479a50cf8876104a860cf3f0e8e3cec30680011afa407486090c58d0e3cd2860c0011afa00b40178ea31e2e42f6303844f082542d679f87470d0e3cea82cc5f908a2104a3a3c0011afa1d1c7939059084e3c5c8418dff000205dc6be50599e7e1d1c79390591d9e42d47068eaea16b3cfc3a38f270c2a00046be8211202e3a8a854c04d1e91104e0248412a0d700bc80e4ffb8fa61ea23a3c74720b23b3c79f84a70d163cd273fc61720d51d1e82c8ecf1e7e00046be8dbf21523be43a38f5f2156086c7574747a1523be485a80011afa416476780551e7e1d4c3ad80810e8e366c0468e7f1bfe3fec7938615043639dc7574e7f8e8e366c21080011afa42f478b84271cfe3c9a85ed0b50bf20134113840b1d4611ac12b80a48e8f1d1c79380011afa39fe84e8e7ea16b00046be802d044e3a8a854c0011afa42a4017802b1e2e420c6ff50a9800235f482c8ecf1e7e015485487550ea63ea47af90ab1d5e08447a28ea30df2429c7a150ab8c2e1ff2853c2e9214d42a60008d7d010205d40bd8e551bfe42748418f27084e3c5a7fcc0011ff235f281bc617005240da853c5f103b141fe2f987c0a0eb00a480e505f85a20c8a81ad0351e4d41661169057a08a3be23a3c0011afa1d1c21380491e2d4116000817d1af9410e30b8059206f0a4c040900703ed40d62538dbe9ff700046be816d213a395273fc1711ca939ce21f840a8e8f00046be84210856109c73940019cfe3c9c0008ef904623cec3a38e679cce3b3a73fc0011df239fc7fd80011df21d1c767821901f603b47578f351b7e10a47e34ffb9b36000477c87471d9e089411882191d463cec75785e91cf21dcc7af8e6b1ff5407e0d28a08a00b017c73140018002146c79d4e798066095c7ed451b8e063d12242c0630616428a000c7471d9e12140008eaf0a3610a479a80670c261d1c76780f501f636fc6cd8e63811a39da28dc51b1e2e41947a185e5000240dc757451b80023abc243c0670c26179c212903480031d1c767821d1e76000422c8e648003087479d8487041e3a8c00082e905ce3d0c6ff9065007e141478b814102263954731851b1e4d398e21280652199396e3ee854c8a371d1c767821d1cf1000610e8f3b041e3a8c2f4848700da346c68c851b1e2e05e46ff80010a063eec793813f0e86045c419858b08c214742b54487890e396c37f8f3a9cb7))) (q (q (ReplayFast.packedGroup 6 0x2c6e39b90b893fb25cc17889fd14461ce439a8b1aa21f1e943c5825e96370e640dc8a6516360e4432983b50b320d2416583d507722a74337872110821fa4418910b0e2e02642b6819ea21b16147fd4e67868a0f624fec97313fa28a639c8a23859640a24fec1b10372270a4b9ca23142a0d244b949ed8e6a059a23fc47f0a8e16ba4edc399023e06624b9c2f113b6194c1c88a23142a443c1ee89fd07aa0e841dc83bd145227b442088310e2e3dbc889897293db27b433787210b224442505c4d1020d27f688b8a291446285488782f113b60e644b98f6f105e1e447a9836306be0d844fe8a0b221a0c843608e672237038468d4e6793da399c337871ca21b07b40fd89ed1cce0904158910c944f07ec15249fda22e28a45118a15221e0f7417889db073225cc7b7882f1ea606041ca89fd06c60d7c1c883af059e1e9412089ed0e72289c2c887210cd2446607082a8a22f288c50a910f0e6a0f7288ac39907b1444e2b6857b033e02e451051118e72289a887ca23059628527c7c0b91f1d44363378294a21709041588262a21315ec23e510788c2124a87fc11f09e1288e1e58f4f0386289c1788a2313b52c66334872094471e0c51483a90b0a0e0c15a865314461c5c41b883b0f1e1d441e8832b06660cc42cd84d513fa282c2dc86fb073a0b4417e856103a602641324a238aee288a3c1c5850e66167487f42f196320bc41e58f4f21ca1e0a882c7dd09e53d2623390f68e3f1d142e0434b87521c7a178cb19069625cc17881bf144d0bc658c834b12e628541cb857f05921ce479a83dd07b6282c195834506d627f416782f1144714dc51148a381c20a8a44fc3bd072e0b2480b434b963228541cb8f4b220a15b42c28589144e288c1648f4906964154514434b9e9628842638397016e06641648591113e16bc3fc88310e2a1c5c4fe834b0e420d143378e0f13d9227e2c888a3113e210442388310faa16bc260810b020e00fc03480d5004a04c44fe8715871a1acc38a5105872e36fa28ac7e70a29440e19e83d4a20319bc0a250ff89aa16e287cc0b321f143f612282bd01c219f41e382a8a1f719bc39050f98152009287bc0d5012d43d616381dd046543ce2ad8498a1e317fc85650ef8ca243b61e88f670e2d43ae6ff8478a1d3194423c5057873e415a41ec38d107a1c52873c585033943961cf85851b7d43660ee82fc9d5f0e5c15d8eaea0ef106c2ef5057816e06627fdc4d510413fe633788149fb30dac7bc4f5b90721f542d74b19836e06c40dc8f5b1fb20b2458c8f4b20ae270a58ccb19137e3fe458a4b199ff62c6416490578e7240a258cc9c31b7e02dc2b6858903322c6408f865120ae16641da82c907aa383c1b58a9d0cde1c8442088310e2e0e347bc8ac8a0af0cac19f834515ce2b24167838d0d6620f438b4fd99e9e3f642c28afc9ff70b247fd8b1b20ab0ef480bc73507b53fee1648f15138a3fe605b8746902b20543904fd99eb636fc7a74f5b872e0e7c7a7cfd9037a06c450a4f498ca228827a1c6531ede3cee825825e9e6b0edc19f83d89ccf0ecc1da89ec8f370f1473342f1871a1acc09782f10f361e643a78835032a1c6404c864d04fd20f641e82f09e4f0dc413d4f1786d609ea78ac3bd0e6e0f6a77cc13903393b3e1618eaf87720f6a751c3b905513a0e361871e9ceb3fec23c4e6781ba3dc270ec2cb07b91f9e3f388469bff1eb441c4dbf816e067a6cdc2791afb092432e4d49809a3f1269dc3b7066e3d3a68dc1fb05451d1e2c28f8c8ac316140cf44b38966158403380651a7515862598d4900c634fa259c05700b2016c70e44af8be639e2226c44d1d0512762fb85f91e29000e0388f5a800336fc3a38003093a00046be8d1b1a3212cc2578561004e00b4017802b1d463c5c6ff85fb09f642b22b0cd9b093a000c2588f27000235f42558f35085615840404d9b893a000c6df84b11e4e00046be84ab1e6a10ac25784b30ac21d1c68d8d190eaa1d4c7c88fa91fbe398420a8eaf0b76073403982170422086c7678ea31df239e401690a71fb607646cd8f4304a20b9c0478dff008a3d2478b83f908d603140cb8f750ad6045c0124e558c3a07da6dfc63f0e8d345e7ff8e788ac3127400180010ac235f23a3c003093a00046be87470ac3016c2b04747800612743a38560822b045416e47479e7618440008d7d085a345c013802f1e2e00ac6ff80291b3610540008d7d1e7610b430887c510161d1c75186071e7636347a182f90a1240d40f580c3027d345e0008d7d1e7610b43088ff88ffb01cc150435d8bd200b43aa87531f523d7c3f781d91cd20e24120835c8e8f00046be8f3b0e8e3c9c21687c38c22405a3cac02d1ffe42ca3a3c003096212721aec61300b239a485182cf07560a5c3ca835c8ac312c4793451d89da158228dc7571016028e30986368007028c0008d7d1b7e01540018f17005e02043ab880b0a3a146c6c58f3a8a3b415c28e8eaf0c261c1c79d40a3893a00046be80031e2e109c79384310e8d000e733851d1d5e00046be8dbf00aa345c0518d9b2106140c79d80031d4600b41488081084210d473a8742852317a4016861300aa1d543a98fa91ebe1fbc0ec88011cd2428c1678389051e0a44265c7a50f16098a001c51d1d5e399c02690831e76184c28180a31b3600046be8dbf00aa181c81a810d215a) (ReplayFast.packedGroup 6 0x188c6d9916982da30428b0ccbd17d245843aa8f910a3a1bfc689516182da0204608805b213a335a03fc4af0ef61d5c03f8cd700b6109c040407f895e1dec7d587570ee61d8c03f90d320fe45845de407f886201fc67784a5094e343c5de808d051a03328b3c043009a2d7c8b2c17717d145862538ceea2b702340524d27813a0214085809d1a4e02142558100a2b306244c3803f00820d941b9823105f6049c524515788ee10cc1fc5151886a12c4669514d8e06339a8a5c189024e261a871c3f90f720202534c4ed14d11e5e7d487969a4f1a3c3428d0111cb1c0c69348bd8632414242ec4a719e51cfe0c48193130d02760c6818f0e7e02740e58fb521c6009445e885d04b6454242ec5570ad2126c1bb818906da2e4c687914b054a315414588e5013e21728a5c21120c71a2467e48bd86ca0ddc13f809d031e06340e580250b9207ac0c4836d0316223442b8f510366231a04ec73f06ca0ddc13f818d06da063c8a5915b2286457445e82a5039a009404e915108ee458204ed1430312215c5c98c33013a453245ed143031a063c45e915720c6343c619828b006631540e6914d0049418e45e915d0ad206342af818f08ea11dc8ac8cf3096a0a2c1f590631899458e1f584bea2b306340c784d322c200942e5840b22b145861f491598d0a33028abcb9322a31a145ca5143a2a2450c5c9515184ae096c619514fa29e0a341448c58a29f15a42af85570aca2e8c1458fb0a2970d941bb827f0ad2155c63d914b16f91cfe1b2837704fe15a42ab873f18f62df4871914ba2b2308c12e818d031e457423a847718e231a41f48025039a172c205845308a208da871cb7d18f615a40c68557031e072c7da8025093631a41f584770bd600d463690e312720fe404587bd16861d648a750e3884a109c63a822916851cfe1b2837704fe15a40c6836d0aae063c8a591510e7e0a8c87181cb1f6a009424d83eb22ae2dec5b98b83170e017c6e88425084e2e3c1148b2ca2af096c8b088bca1c70db41b2837704fe452c39f82a322a215a40c68557031e455c12d90e3117a00941f4849b22c3457423b8c4505122eb28abcb7b16e62de414482591179438e1b6836506ee09fc8a5873f0546454412d90e304b622f42ec85d30b9619fc15988c309a2134c8ae840b08ee1cd466550e386ca0ddc13f91510e7e452c2e585690abe155c24c84b722ba438c8ab473fa2a20d941bb827f229615a42ab84ab093212c4255818d031e458412d915d22ae11d41f48fb5189a333c01282830c3a019c2e581d708161dcc210873ea2c312ac3488b8aa2bf401c040515d831a063c46588cf0049455e8ab847508e22e0a8abcb8b08ee32d28a8c36506ee09fc8a5818d031e31548a880250396172c8ab8cbd21c6335c30e8b93039630cc01985cb22b6102c210901d01162d7a8adc5690aae45662688498a1c715a42ab915921c6102a8acc441087e08da8abc36506ee09fc62a81cb18662e4c12b85690aae0fc4257849b0ee6232c7af847319de455c2528cd6a2af18740339156a2a30d941bb827f229631545c985690aae0fa41f5849b197a335c01a861d00ce454461982570be6233c7ed84730ee633bc7af9157a10212ac5de515198aa0fac66b861d07d232f401a85c903d6454467e822916be109c80e515198aa0fac66b80670c3a0fa465e842522a2455c3e28414a2af1e1c7358693177a03d4677515187d232f41f58cd7084a18d462a8067006a2d7c11d82f505ee02045f48d130eaa3e4428e514b831a063c0e6802507d20fac8a58b93197a335c01a91511866083c1088b5f19fa455621991538c2240728a8c3e9197a00d412b914da2a233f41f48cbd0be600d41f58cd7043a2d7c213914ca2a30fac66b83e9197a10943f788c90ef6022c3ab8b5f229f016c040514b8aae15a41f4849b2296155c2b483e90936096432888cea29b016c68b514b87d2452c12d88cf08ee30a4108868f1971452e5bc82110d1e2e3a8a4cb950d122df245ec18d031e22f445d8024a28709645bc513f839e07341514f4f82aa056c0124201840208da78ec2f9226d3c261f483ed092535be1e085a502ba06b255ec58f0b222c421a7c3c102b206a2132c0bf03410986132834f04c1295e2c88593143d27f67848d6f084e3c724b9c42308623542178c973036e0bc223ec0db083a12e2178c9fd12e606e489f8f4f08fa2bdc1788a570a662bec05c8561073a2af474f811f06fe194c7f78af98a6e2be27f7c5770d661c647f7914088fb27f44b981b9227e0bc452b914308f9451e04182c10211451628c84b688fb2bfc2cc857b08fa20bc7a987e3224a19a43378a8f09aa038429984b90a6e2bec2088af90296136c289514393fa25cc0dc913f0e6625cc4fe81b9227e44347a7514189b613ca89fc1b715f944f636b83c32277169c396513187060abc898513989a23f3a89bc60503d544d62d0841d097d0aae36a85a30e590a9e155836b054d44ce36a8d8ea24315c489051318482098a897c0990205066e05c819aa25b1074333512b8562090432a809f04c544a672781a51b7944168828834a24f19bc892c3b50b321c82891c2e10f4944867ad847c88cf119c04b511f87720b0c1ea48158ca2131c40a50718b9e41c288ec3b707a9445e2bd8716899709042655113863201dc7ce511185623fe285cc39507b1)) (q (ReplayFast.packedGroup 6 0x10d465a431996ae10bc5a642a1854204940288e07086a1e22150c12508420144002909b08661a2466084891a9205dc5f6412580a23194150831920e600a4092884b173b454c3ae484b824a319402882a1063241cc0c7818d03960fac012804b094e212c3a98f5f0d122f044008c590c6236cc5f6816d1829212e01490d30102015c3a48b9c8ebb1a2466d412598ca0a8418c90730052063c0c68fb5000a18040e581890c86438467183e10bce12ac2528bb1011a015486987551f221d741fd83f909d611ac330825103be0774050802502862f74092812f10961d02870cc6505420c648709073831e06347da8b8320e62e54017915486330a840288c650d120c645bc8b95005a45562529153170d32162ff8c84863301441508c6500520c640c5844305e1452e28084068543014415091438d262e2a150c5690aae063c0c682a11f6a12540028601217e01443498788a2271d2460047898d1233ca150c05118ca438415091130f12014218cd153054318d42b4855f0aae159474087950d12016402a805719b631245d88c0505420c6411e51138f2a1a2402a80570e9230542588b9ca1c300a48a9509b96c641ce34480509d3315a42af84b498cb01446328e078d122d8a691c4d305e1339e0468e0698cb31945a6805119ce1a4c5ab4ce7894a2d4c25590cd00c22cba632cb2d00a206340c78fb5167642cc3448fa916c620240c7818d1f6a2cec2f4904918c9338e2528cb0990b12248474c5f990a18ac3138c5e990b348c3178c5898cb2d4c34984a516ad26fe32190088eb7338c67386e719bd048e0e581cd0469022620c82f080ff17fc3b0405183b631d403f8051000a0ddc1b280890eb62d0c2198435085a31a46388c6d009e0134244827917a6075c091475b808600fc6348bd3084a31b43a4816b17f51d260c6818b0a460582044c1db18ea01fc7d5802716fa15a40c485570eb6010c020803f14d231a46118bd318e212546c184730f7a1d240ec8127011226fa3adc1db18ea01fc7d5802716fa2d0c3ad8081190a3a646324fab8bce17a4634804f18453a6674c86f719113a663ab880b1a4f183c31b4c858eae202c3aa8fa91f22321463485e71b0631c431b860d0c2231fc2528c6c990b013c0268c231f9a2f4a3adc18d0316016c02c805718da30fc5fd863121c236cc2918169063a31a46388c8908e6183c003405180fe076c00285ff0c0202140288b43031608f411b911302e22fea03fc18f031a01fc01283eb18da1d6c0ed8c75000a1edc634842514d22d0c02d86110bce2df401a8c8509d641cc1fd4c858eb6076c63a80050f6e31a40c7818d00fe00945be8d27190a0fac636842514d22d0c02d8611006a02043ab880b1b1901fe002875b0f6e31a410081db18ea2df40e68c3f1d3210946368db3094a129c5fd8c7f174e018c03f4e998396073453482369a4f31d43db8c69031a06241f58c6d084a1c046328a69168605ec09e8bd294d3062c22c82f08f6f17fc22787618912102a3adc00503b631d40c7818d0e7e00942e585d906ca0ddc0e582790eb631c41008761084210a48568c6d0a5e107a3b0c1cb039a08dc0c5845705e11d6e2b48557092a198239fc0050ad2155c1f485c90bae125432e45eb8bea197a1f8c30d11d908060c6818f2135075e2e68664814b015c040409d8c863eb2043c61d0856407203fc6171d31001604e807f18f62df40438c69009e308c12e804d17a6010c5a1802703ae1ddc3bd875f0eae076c63a820118e211d421a80a5000a0202100cc751846075c3bd8757168608040918c6d00b610b404041239b66048a100cb43031a062c0b6820102be2fea0edc7031919048e0b68bfa810f01fc5be8c7b013a15a42ab83f10bd611dc24d808704ba308c0208b43004e048c1fc87b71ebe012c5e98041168606340c5816d02f62fec632905102c208341838523187e3a14636412386ee0db41b98433084e10c463a8c6d18e21294310909d094e089c1088fa118fe32241948ba718ca30fc149830d1509021e2ab856907e2126c03f8b7d18f611dc04e836506ee09fc043804100962d0c5e9812302f63192091c12317a60bdc8a58a4882472f4c1f885570aca32142858a68810f155c2b483f1093601fc5be8c7b08ee0274013836506ee09fc04381230e0a3232091cb43184611dc2f5837706da0dcc0eb877b047a08cc7d5862507f2109c2188c6d18e236cc3108fa106463e7a043c189130e00fc0c98bd280ff02741b2837704fe15a42ab8d271726459c24d8cbd00fe2d7c02091430e7e021c66b8123177a03d4677847308462982091ccd7008230cc2f981c7007e2fa41f08027011a01840c980a10eb61d84004877b0246076a831c18b05e11cfe693836506ee09fc04e9167197a01fc5af8041007e2fa48a185570ad2126c5c99063094a33bc239873ea0c7349c68790631a4e027403f8b5f008230cc1b2837704fe459c65e8b93228600fc5f4844d22aa33bc2538bbd0a4616f460851558aae15a424d847322b101fe693809d22ce32f45c9802700fe30cc025916119fa45ac8aa8cd722db12c43448d0ea2d7349c04e9167197a009c5c9807f1866012c8b08cfd08662ef486987550ea63e447af8d831cd633bc62a86891a1e45ac252901d19ad45ae30786111a32335c2908443106545865f48cbd22c2109c2188cd719de) (ReplayFast.packedGroup 6 0x315402a808d01320324687810f21a6401c044410f898215a42ab8499084210ac21a843119ae33f465e85f91ce6373c005852f20b90226046805518aa022460881c90052434c3aa87530eae3e447d48fdf0012202c730828919ae31ec0b490a31f2e16fc30d8cfd0e82000408786f517d2327c24e82231865127626085690aae026424c907f214e32f424e804d1ce505a618581f10626327c00086f519fa087c27f8c32811331540148055029e434c3aa87531f223f7c7308cd702d23d7c8518307011105a62dd86130c3633f468c8823087e1f0465e414f885610d466b909d19f902263a98fdf031a062c7308cd700f202240b440c98526185c74b400983921d8c7af81f703e603242df814f0011426e03480f3000942262159150a00b15fc1c987169cc731d42168c6c9707114c0378bad084a2ec2524c1b1113109be0c6818904dd17ae6088175193d027600b801906e6159430f809c8137014404d80db165d026e063810080a3026c04585eb09a2014242bcb83171e10945c34051800a0d941bb809b00a201045244051831a063c02887618b92172c0124051800a026c1bb818d06ca063c3b080250bae0144114909a80a3063c0c68761004a175c00286612112063c0c68761004a0fac002809b0bd6114c028856906ee0d942af8279041e08948ae900519623114308806710ae114c62284ab1cc62eb28aec3eb18a2334c30e806722ba12ac7318bb8a2bb0fac2b4855f10ad40161f5837706da401415280f5229e2384212875ca00b0fac1bb836d09560a8c8ae842518922ec43099004a2bb0d941b688e105660f5448a5089831e06343b080250bae0fac002809b0bd6114c1bb836503162e0c5c3866104f208a48448b8e8ec300141bb83650396176484d44538bfe010c229876090af03d425f45eb813617ac0e69159000a215c32185690aae12541bb818d06ca063c1078279010a00942e486609fdf10a42178cb090af026c2f585690abe12d40e6818d031e0fac8aa4855825a3fba2f5c09b06ee0db442a85eb054a3a641f5818d0312063c0c58085004a1cfe44781b110b117ae083805110ae1cfc2f5916aa11f15a42af85570aca2e1c12b8e8090ab041c39f885700a245c42f580510136215c847836506ee09e48b785690aae45d41458c1f04ae215424a915d188945d62b48557186a095c42a849519824576239808522b945c68b5917122e731443448c58a2e30a2c3498d00a2df2dec1458b9490ab21548ac516b89621a4c669516797720a24628515b983e0a245d05159831a063c1f480430049455604280248e7f1cfc208836506ee423c13c88570136014400291551d3217ac8ac915b085245862118cb8a2b306340c78043004a45648adc08b20c545661b28373084210a48788c2f0a02140c12b8d0517ca0c0c17688be8bd70014321836506ee423c13c85eaa2ab10442b4855f0d262e3c3ad84b4a29b1764332508f831e06347da85690aae125404d908f0009452e44181b11169423e0c7818d0396010401285d70c02197242bc09b031a063c8478ccf07d6215c870c1cb00820092847c09b031a063c42b8fb5196a062c84748579716026c0288377031a0d940c4818f031609e41418257010a2154012888d0362215a42ac189031622240d88854a13709e4330508f8452022c6759089884a0bc2839c4111d313c7607081048eb717d47c345ef81021d543a98f911ebe0fe480d85ef0eb52dbe1088c48824b10c40924a4984f217124c0c36d06e6188484e832291cb1a2c47242a196ae1a2c5b141c78102401c73f409b8136042a092c4af1f1641fa04dc09b094e040204dc12516de026c6694121831a062402582f50275026e0928b6f16b6062c15081cd013632e42138d22813701445c7800506ee06341b2818f07d217fc7da8489004a09e4026809b089e452a04dcbe5185e095c0e3805b07c600a41b2818906e6341418185f105da39e4524898102421dcc04d800885430a840928b6f1a0218545ad805b00a22e3c014818d031e314414581f70f0e1d5c040842719723ed411b4ba396f631646248ce717452dbe0c7818d06ca0ddc5b78279039600142fa84d103be00942eb865c9cef00a40178b8299570f3c6554d498ad2157c25f4c158c2a40725bcc05f1ced2dbe00284d10b890a86002864316de17ac150477b805a00a45bc42a1800a2dbc642812500a22e3c5ad8cb900520a8461784af0be61dec3ab8c151a2e434c02d8f1c982b109c6a442a18542180460a908e9e3b334c2588bb898cb012c78e4c15831613341784b6f800a04941bb836504f22dbc60a8b8f054231926a4c4a519a531960c7818d1f6a32e430084a519a600a463290891a1131962528cd300b600a432186eb1a0a17bc32e846b21c530561b2837704f21bcc00286430abe0db460a87030e59305630f821106ee0db433f84ab05452dbe092836506ee09e41508b5b0c7e418a150c18f031a3ed425282a116b61e263818b6e85430a84213914d19a50a8665c8703199504960028377031a0d940c7812505421e245968fb504f23212596c4a5109610cc2168ce290972d4c2128b4c8f1300141508643024a01441bb818d06ca063c18c85ff1f6a09e43c48b2d16762d5c12b8033216610a43bb8b530ebe12c4597915b08d619923c4c125054210d42168ccf0962041218cc3190866)))) (q (q (q (ReplayFast.packedGroup 6 0x322433f872519191ba624487648bd731341448bb48b9b197426684b68b7f2e8c61f426f809a09ba2dec0450205149e29390ba891705c45bb443f834a30320b4c16919d50a6614c84be86bb06e40db892c852306240c5889d10a6070445a417f81da03cc0284169a2c2334a0a7c18d031e1d820a1c18d031e175c2ec8024821f01a46e440898ad2157c7eb8050810f173432f4005800a021c2698cee800b418c0448cbd000a050c608806b00f22d7c66b842d021e33f20a1c005010617aa064c02921a60234004c0090ea502260c582f1000a02245af8433084e33f466b8079182205d43838c9e81130014005806900de01ac5de8cd7084a33f41148c11010e33bc04480fb17250226619818d06ca06241b9808917d204f409d85050e0e0bf2044c08719de16f407f8c7a800b0324002808919fa021c677818b01fe2d7c178842d0866335c65e8143009a45920a1c3eb031a063c01285cb09a2102a064c08919fa021c6778377031a0d940c4818f031603ec07e8b5f05e210cc65e8fb50092122c0a74089810e33bc0b4808901922fa40bf814318a905fe04480c917d2021c6779059197a00bc0bf8cd7084e422a0bfd09d22d10326064808719de0ddc0c68365031201140bf827b03ba04ea0bfc189031e134406240c9810e03f46774089810e33bc5c9800502fe335c25384a5177a343c046808916be015410b80c918a905fe0c582f102fe2d7c2138cbd021f420c383810e82ff021c0448cee82d302245af410f97d205ec64f4089845e03ec02840878ad2157c2608087096e043c0448b9306ba01241f48087177a0ddc0c6818906da063c0c584ff00de3154012816918f60a8c144873e82d302245c980f9021f02245c9835d00920fa40438bbd021e30cc0bf8b5f005a015421f84ff18aa16fc64f816901021d543a982911f523d7c67e90a72036344c3748d188b7f2d7c2df84350e0e33f22dfc35d07d202245c98049087e13fc62a8b5f0b7e021c5de8055021e30cc016817f01020a441168cfc887f021c21f45bf810e130408444ff831a063c0e6807b004910fe2af8569098212da1aec10f186632f42f9803b0982155c2b48493010e2ef40448b930312063c1ae8b5f0862015404081250eaa09447c88fa9018a0fec0ec8045025a2fa21aec37706ca06240c7803d01f2053e13d80c4824b17cc01d8fff1fb5021e0448b930e82043c0448b93098215a41bb83650312155c0c782ad04f603b45af8087024a0314249814f03160bc421f85be824b021c0448b9301da2d7c0c58049197a10c4178844922da33f2043c10f01122e4c260837706ca0ab413d80ed16be04940c6818f0316335c21582f1010e31540e68073004a0124022845b17d2050e0bd821b193d021e0878c3301122e4c0768b5f005a021a092c1890aae063c0088f090189043e0448b93031a063c0e58047021e31540a181251f6a009465e83eb19ae0d740768b5f005e422a1aec0891726063c02384c10ad2063409281cb004a0fac808412586ba304403584ff16be31ec10f812486bb0d7426085690abe1bd425b474181de31ea37ac0690bd705c45af45bf8d2633f227fc35d19ae050c0878c5500e23f1c5de435d80a6050c0878c5501122e4c02384c10ad206242ab818f00de01d403c8b5f177a30441ae8cbd092600bc062826b18f60a24349808119fa1d4c7af81f703e6186c1858d190dea327a1aec07900ea01bc5af8c110286043c1ae8cfd02ea327c10f869318f50d766088bbd18aa0ddc1b68373087e088c1138c7b0546327c18f828906162a0a0a1c14302d32d7c0a7c4350862053c67e8cbd1822420c0b68be88287050c0378cd7085208a467e414381122e4c02381cb031a063c7da835d0049043e0c6818f021e05a45af806d02863ed41aec3eb197a108c66b4169821e06340c7842b0862335c65e807b1f69043e26085690abe3f540448b93008e072c2608569031a157c0c7802507d612dc0448b93031e011c260818d1f6a072c01283eb031603b4178821108b5022604c8089177a043c0b4835d18aa01cc105800482d3043c0b48b5f098215a42ab809909321084218876519790d76087816916be02245de809906ba33f427f8223000913fe03882270bd50d760b48b5f0052016404087551f22043c26085690aae026424c8d83197a1d9429c9034821f05a45af8029011205fc619810f19fa10d427f8c5500b21a1c040879506b913fe0b48b5f01122ef404c8073000a084c092c17d193d043e0448bbd0132043c62a821700e60142087cc33024a32f427f85f907d205a45af84c10ad2155c04c84990abe0dcc2b284210856043c2058dcf19ae203c005800f0c4618842808fa689ff05a45af80590052062c04087531fbe0bc421f8e6119ad04960b48b5f005210c4092907f18f61ef410b875918aa127602c808082d302245de80992135050e0c6818f21c102260a184c10ad202245af855f018e112c25b4143898215a42ab8099093202245af855f018e12dc0a18cbd08e601bc00283eb031a063c8aa8937045e10bc67e414380de010c8ac84410b96102a044c0c7098215a404c855f0112050c7e980508287031c26085690abe12ec0b48c9f011200a404c818d0312043c105821721a630cc67e87550bd23e447d481d920fe429c7e682df197a344c5f4804d0a12050a0b4c2130113) (ReplayFast.packedGroup 6 0x3241938cb9005e01f4002860d010230bc3aa860104ee07ac7c8823b05ea0bdc5f2851d1a091d96064875d046e314463a8059064e32e401780810ea63d7c73f8d01094a01f47fe475d846e03240c5876507d613fc0228be502f61d7464d8057117a30323aec23701920c9c65c876507d613fc022875d17c91d96193807d000a06240c7818b19a61d946178277008e0314246880e8ecb016c1938cb90c1a01145f2805b0ebb00bc040817b0eaa326c7c8851d0e023412306c3271972122e2f9802f0312063c04081250eaa09447c890b501890c9e002818d0312063c1f485ff0092123c20780c504a209dc617802d091631440e684ff004a334c029807300ee02045dc8c0d0eaa1d4c7d48fdf1fb63a2c3f985f11a02342462f8326891700b402c80810eaa3ea47ed85f10a02341211bc0c900fa00140c4818f0c1a0fac2458237004e00bc016802b09fe1d943ba80c50f8209dc40642378916183406482370eba1ef41f5841109fe01246718cb48ebb0324306823707d61d7427f804918d21fbe3448cc08ebb0324306848b046e00143ae87c119e61a24638475d98d231143f780590eba02023e0c5ff219d1d76634914f10b908de245860d019200140c4818f0f8208dc005805300ea1d7424684a5018a094413b8081024a308c8ad885c8ebb31c43ae8c4c846f1f04245860d046e1ef62528c4d00b21ef425284b10ebb2ed48af8800846f1f04245860d07d6032403e875d187e31c402c8937008e08da49bc005091a06340c4818f004a03140e58251024a308a3aec7ef229e1d7402a808110bb1d4c7af8e6922e51fbe063875d8d121d723e0c0c90c1a0fac27f8045091605dc5e98be10d1212945f647bd894a31c23aec5690abe155c2b2885d1f61122e349848b019201140bb8bd28917122c30683eb019200140c6818f09fe1f04235848f0fde24dc04087550ea63e447af87bd1fa230a462281cb1002009403a875c926f06340c7805300b200940e58c1e8fdf18341f584ff00fa074c11b47c18c1a0fac27f80c900fa00140c4818f0ef7031413b823689170324002869309151dd66148bd90c0209dc0f582f504751836064807d000a062c306877b0eea009c017802d00561f0426087ef091e203a3f7c189031e031413b8c29179a17fc281840e8f8301f40028189031e1d940628277101a1edc61447758d261f048a980050312063c667848d01e203145d8825104ee015461580810eea1fba407c45b05e11f060028643016602d402380450092062c3e087550102016c02c805717ba3124602817b117a32523e0c0051f521f045ec8c290bd2076433082ed0bfa33123e0cf9122a62f740bd851d192a1c0466f477b800a06240c78c6d00b6122c04087550eae3e447d4880b0ef61ef40628fab20911ef6235848d091e31c47e88c688ef7001412882770fde308a245c189031e122a3b0c7ef1fc21052306c0c90c1a1d845ce4765891a123c65a4761800a009c017802d0d121d82101c5690312157c2ab8565031e3a041018cb08ec306240c78cc1040630d23aec189031e2eb41018ba08c1b03240028189031e1834245c027005e00b46348c230407123c0e3c27701890336013901c819301440668073040603248b98c3e81930144066807304060014064848b038e1d7401491488ebb184c028805301021d4c7af8e690eba0a2c80e8c6c8ebb184c80e8cda838f01440298c75171e31446808029038d122e028800b0eba122c3b08cd2891710b43bd4203819a12ac02880cd00e60324101848b19a62e3c62880292115122e06480cd0406122c308901d0052450c5be448b819231b43498cce84074224675842d199d0336064805100a6001410186010916334c6368bb1170e02343bd90d30ea61d8c066828d0eca336a3cac4d10cb91dee21a8ccf084210cc3748cb089170144029877b085a18443ca807720ea18442168b73202a122a3cac42d00a2014c3ca802916fa2dcc6e88b7a8f2b184486e477b800a31d45dc8b8f00a2002c3b08ce71a02080c30080c90ecb190c2b4855f0cba134425b42038192014402980050ef61d7404087551f52080c3b241fd83fa0a8a3b2ccd318da423c3f78c2a84071dec00280c90eba454c028807d046e080c03b80530ef60014064875d01021d4c7ef87551f52005c63a8c2f171e2ee460684af1a2e339c3f98cb90be234046848327864e34123aed00d00a2002c731875d085a1d863b0842b19d51d7666984350866333c6588c850eb91d8621684270f6e32e23a0cba11d1630d2306ce6318da31d463f860d20390326028807d00f6032411b443b887601fa39fcc75086631a2090c6171cfe07dc1498ba68193014403a807b00f2014c03e80050476032425286f5024231fc6348c3f174e31d45be8433206d0486090873f17821a245dc473f89161d4c7af9173100242ac68046f588761ba2090c00508421ba439f8433180204840b68bd8819301f4028807b047601e400586f50192108403e80050e7e10d418c8c0921e2140c0b68be08e7f3034090816d17c9032603a807900f6014c39f8b8f181a2ee4628916701911cfe029807b00f201d43498009976a30245c58c4d091600a404682890011122e869848a8deb0db4028807506ee01ec1518079000a30fc5d38c7516fa2fec6388029086a410c8698c7f0ea6190c3148f5f20c2)) (q (ReplayFast.packedGroup 6 0x245a1809b000a06240c7802d16b6017459d804704ee03143ad848d054101760138009005a2d6c0028b4301122d5c02e84b111c9027619187be80bb00240028027005a2d6c0448b43013615a42af8b2f00ba1d6c25d405da13a2cdc02e80051f822d3401d85f307d609440598fdb09fe1dcc59f8f5f210239fc30d8b6316d602743104089a13a2cdc5a1809b06ca0db41b9818b094e123437f8b2f0e061c1c2e290d916ce06941ed8b4719560ba44fd402d8012026c0028fc120c60c645a18027094a381a013c009000a062c0168089004e026c7e0884b05e1009e044802d000a062c013810f00a23f041788fef199e109465a410f821e009e044802d004e001422980fb00a207f40ed8c6d18d2109453441db80d601b40ed8c49170e30140b4c61302d107f6034818b17060bc20edc06b00da18440c582f1084a215c622816918010226013800918ea2d6c669808901f601445c7806d00d201ac6288bb9181a071e30e8169811a06944154089804e00245ad802d000a15a42af8ff3031601447e0816905e100b6016845901110326005803d00a102260648088824b019c3de412180761dd2066c067102d03262b4855f019100b60138009000a06240c7809b09a6116c0168049091e1dea064c0ed096d03062f58c70805b2d6c5a98611039a1084002818d0312063c22d83e90bfe01242478025081e0314029850304a209dc5998b3b006e1d82013c63f0012009c10e8788804f00142fa80270c8607f43ad8051005702ec32e4027801200b4015800b00a6020c00480050312063c04d8b63167e3f0473f8b4d004e1e042468fa9018a094413b8b3b00fb00ec2f98fda80570144015803d046d00ae00280511f8217d400481430e061974246802a805b15a42af8b430eca15a42af8069097d00ae39f802b18da31c463f8c3f18d22e9c0338423102d00ae39f837706da0a94028818d06ca063c013914f007a0f6c1188cab11ba237c012402796a62d5c5b18b4d167e108c7064009800a009c004802d019200ac06085f50ad2157c03e8073097d01f62108051028601f2060c4210bea190c0fe805100fb19747e0848d0eb900ae00280c9005a01f401581fd0eb60304028402b805a3a640028027001200b4064807f0056109c0be8707192900ae6a4873f00e200aa016c02d00a201d403e8100805b0fac01384ff019201f40c6818f005a01d401281cb064d00b600283eb004e13fc064862306ee157c1b682a3005a190c092867f0e061884396402d8ad2157c25d800507d6009c27f80c900fa06240c780cc805705c460040098192062c004802b088a0bc2015c0050192009c00481c700fe00ac0ed8cb1005a014402980810ea63d7c0908073189239fc2558cda8243157c01585570ad2159400280c9004e002403f8cb1005a2e1c0ed81c700a2014c04087551f5212bc74087531ebe115466d812116dd00b60028189031e123407880c5176209dc02a848b18550026306802b0192002410d817d19290026015860d0012009c00280c90312063c6248059005a074c13b8203044e03140178c9508d617ba016c60d0056312402c81db0012009c00280c90bea30ac01680810ea63d7c73f8cdb0c86122c8108cb0824b005c31183eb0bea1142004c02703b600ac0288125001111560fe80508013014c00c8ccf09fe01e403a8008824b014403e812500ea0412228c6430cfe1fbc2ef412580a200ac0ed80c9000a07f43458cda8057032409280290056114473b908316e9114600280c9024a00b40178451185211547e04451800a03240138125005e06240c78277044e0314247817d1921071e016802f0312063c03f8e77185212340e3412580b6009c06480050312063c22885bb0b7e01fc24680f1018a094413b80810ea63f7c3a08125175a3a2c66045bfa0e616ee2288005019217d4321865d0176197a228c0050192104483184510b7617d4321865d095611547ee45bb8bea190c2b4855f0b99114602d80810ea63f7c7af81db019211442df901d0b7618545ca8d1704221d02228c05100e611422dfc4110b7e453c72a4451a1161f020fec017003217d41bb836d0c86187c2ef87ef0cfe114425581fc8fdf157c1b683730aca1b3439686f90d5111462b4855f08a219fa3bac3f91f163f6a0edc1db0191114607484b680ff114403f40cd891a0314060c70704ee08ca013c00b00a2011401380c9000a03343ba80c10fde086c3f9880102f6002c0288045004e30545f64801982a328a3f9cbdd02f632523f7c00b00a201243ae848d01661712060c005018203223e0cc1518b1030600580c100a11dd63ba80c88f7b18746e6477580160144023807d064d1d9639f84be8ebb1d742138431199d1d76658842b19691cfe02880f11d3103062fa86430cba030432f40cd819a1836064818b08920bc211bc00b00a2011c19340cd8192002c028804700fa033411b83278e0e08ca11bc0c900160144022837706da08dc7d087bf0436260211bc43117c242740b68c08819b002c028804500920c9c5ec40c980fa001406480cd08423f0439f823708660c6459687ee864f05b48894237819a032400284211f8201f40c4818f1972109c2188cd319d60fac246823709fe1dea11bc42719a6002c0228be502da1d2460640cd846e1d74628876519a60c9c30e80cc864f08dc3ae8c5100b2) (ReplayFast.packedGroup 6 0x15040c4870b02320df4049826703320aac7db42dd85ba0df208cc1190d4e0b72684c181030625ea682cf5d08a134067b38fe896df16a45b74cfd868642e262acc5519a63bea597c5a5165d06861cf81a08e470ebc3914cf38712095417482e121bd20160e4880503e933be53e832d151533ae1c3871699cf162474346a58c5a1a92671c3ad076a2bd23ebc3990fad1c661c6871899bf170c3008be099b720c438982e58fd21cf4172825e99af150c38b4cd39f0e190c64f48e58ca22392667c34106411b7e1e185a70dbe19c43984cc58dae1cc2660c39720a90c5e19783168dbf169c2ef86df0cee1cc265ec2d906411aa62a790b689cf139c3544cb9878a03ac89f483d8d6615dc096883c996b0cbc1774cb187720e5c15c902299570edc88147238b2a1c8a162c341072e0b1488e4ca39ade2c3a62fc38d0f810d661ac82cd18bd327e2e1867e98b3053462c4c9b85ae0c8a64ac66f1da52cae2cb8b2a96d70f0c5b54c91876e0cf41eb4c89886618da642c6230bbd31fe31f823a98db31b41504c7b87861b5c63ac7350e5931c60f680c7054531b61b88454853f0f0c36b87352275024e14f809298d30cf41ee4c5f864207b414a4c59875e1b0c8138450840b081415146b785b217b635b85ec98ab19bc77e4679807e04ea023c047008a0bea20dc41b0c65022604483028ce719cc33c4c518706098a322c645097d3136005813c98930bfc02582fc988b0f7c6ff9108987f05340a48a38986b092c2334c33a0961c4a617c6010cbd1c8e3618722840f0b4435d86b9040d30ae3879084985319d433d85de82b305640a980248127024c72e42658b160e741324c2389ca15aa232c4bb0972119483b4c1f9296253c0124c158b2a1b0c22884db029a1452608c1891eea162c4a74b638d562d8a606c07902c9302617e837d03a608fc12f4c0587e613bc600c54b08f12f8611a823d00da3e7a38fc6011f0d0c465f0871683e30ecc3c8831083df07c40f7871e97f71cd45ba4bed87561e925f4c3b30cde0a5a5f2c58709252f8629f872086130c243d24bdd87620ecc51e4bd98b563dd25e9c63504712e2e034806d0545079e1cd81e717152f361dd83d8978318ac33f4bbd8d560bf2367c4e30d9e1ae416a4bb9884a359a5dac2d1063d2ec60d680711eb12eb61cd8135017a06625d3c82f17473d4c2284ba18a9e154c25f4b9d8bfa09f25cac4190b4212d25c9c2d10dae0c825c7c06b02c92e2e01e8278970f07a41004b83858a3d425bec3bb1ea12dee210863696ef00fc1804b758dae08da5b9c5950e812dbe0a381ac8273162409c44758af611d438b4b678b16435240cc2d1169a3dac3868b668d6b206435a42d385a6044c17d4b6b8dc61cc25b3c2d11ed60efc38782068c971aec0f18300849b09343254b6383a60bf25afc41909712d6e0e8885696af153c8794b538e1e09241be4b4d873607a435d82fc86230c4414a4b478ca6090412f41a181860682073c0e720812d0e418871681d303a48634b3f831a0b4c7b44265826a099259dc2cd03a60bea59bc131026a0092599c3a5074e27d2597cf4f03590bce1cd837105e609e21ffc65b07fd21561b8836306ee2152596c37106c60bf2534c3ed22c52606579814b14210b5616a86a88a4f149c01c493791aa23642ef48e58ca629b245ec2d50d723f2a42ec57b0afe272a325c4650c95215e16980248dc31aec38441a18b16068236fc6e10dbd21567bf8dd506f9212e1d383a3142120ce1d283a31515209e2bd894a902f006c0b2480f8b560f24398480d8aee3db209cc1390341200617a827c8cf319e42ef46df8dbe177a245c58909151fce36b8d8e899b13341fe47ef8f1e44c22ddc39d0b751f0632891168f7b078c11e47b583f60c821ffc3ff0c11081e2ef877b040e0c823c4c6531da11dee36886db0bbd1dd61ce819c8ecb168425d4761876644423aec3931e851d562f98e8c8e9310948664741876643ea21fc461087d1cfe2c78f728e2b1794693409b8be2026a310c38d10a9185606c91468c1b0e6c86c45ef80be4202088c185022111461d78450888b166c22241fd8b0607f22f5c0790e9114762bb8714807300e428e45cd80d640f22dfc39f1b7d16ee2c48ef8821b0134086456987763dc22b2c1890f69048630081208abf01ec41944ff809e39f2245c19d033e023c7cd445583f640fa228c5951d0511262ce83c30e59111623084cf097510fe7b1849487b71b5c19143119ea61c8438e854906221e921b6c36b06be0b1c13d43278b520c6606f8f5885430efc68d42378b560f2439642039eb20bc2100c39b1e4e43620fec461099e12620edc6d50e55069602684fb21e105fe2c5819e82871b4c4134121808e09dc0f5410f841206b2064c58708c23a1a060c06b1f6d026e17681d88113087c17f405d899a199a028c30b03f100b6244865c805701a40bf40278be60482004c009004e01bc22583eb019213fc0c7818d004a01440028fc101f6080420f852306da00b40a1814f0ad20ddc2af80ed054612ec0158bb9087e0172015c02b0eb501760c485570316213c0df81bd1162226458d867e805b01441bb836d031603b4151805d18d22eb46228c01051200b202ec05d031610bc178405d86da0ddc151818b018230245da802d834a223a004c02700122d0c016844308922d5c3498b5a805b))) (q (q (ReplayFast.packedGroup 6 0xc1c5d58bc718b718b462bc5290dc92f1e7ef8f5f1cfe428c183870d0e16149437286271cc233725d5c7c51ebe39fc1128bc7175632942588d9f192d2f1e3e28f5f1cfe3f7c80d8bc71a4a12c47308ce4974b111c10787c51fbe2e9420a8c4a974b083c11282210f8a2ea421d88091f222e243148c5a97130dd41b7820f044a3ee419083eb0e1e1c340e58d070bbe311c3028c5d00722f4429180c0888f111c5c4808b10452e26223820f044208943e28ba9087620247c88f5f174a019c81b8c57051633743138d07196612ac5df8d8301da2e2262bc06718ae07d4183817917be14940604ba5841e089411087c517523f7c02081cb1fc6312c0308ba518ae0d9c1b783d5079e022c178891501a205627f1cc4b1fc6315a223c20f044208943e28ba91fbe111c80850379cd6019c5d9501198ae0dd41b7832106ce0f541e7901118963f8e0bc8bd1018214347f1501180ce33941868ad902f22f7c29a80c098af325c0338c42977f313c0338cd0888f083c11282210f8a2ea45df8c57088d316e3448c5a9f8f1aac326871098af129c80884a718ae1a4c64c4c57861a2f0e3498cf8888f2efc1078221044a1f145d48f5f088e39ac5e3830d1755111e2ae836f0d26313c2238202977f0fac1ba836f041e089419082210f8a2ea47af870f06f21c340e58fc7054640dc62b8e6b05162f0c3148d070bbe2ebc30084a5000e2efc2388bb698af0fac387870d03962e941468c5b0c52341c2ef8c470c0212940038c5708e2313a81bc08b15053f1e107822506ea0dbc190901897533d7c1b783751882319c6d58bfd1f8e0c84645830d20363a1402f8c6f17524066291905a9f8f3f7c7dc8e6118dd1f16110820f0452201c3e28c771f8e31027e9c68718e53f1e3098d8d190e18dc2f3906518d520163438c6f0c5232023e2c807044a0884107822906de0dd421d8c9d18a6201466a80671f8e1b043fa901b0642303c3c387c51fa61434060901597ce05e464e4fc78452083c1108225100e10ec4028cd51f8e04946294fc78452342c1078c530e1e1c2c142828b2032340a683c70f0e1a072c1f486070bbd201611488051f72342a402c229041e08841128fc719760f841f58c53193a1c3c386836f06ea072c360861b061a0c8480a85df0bc218043028cff1a0e1a744028d03206e40fe14484b1177540de629830d0c3601bc0fa87850fda1b2c286844b20b92016145864110094056629830d06f20dbc31482a51a060a2c2258a829f8f0fac6298c9d0e1e0de42b3870d06f615741b7855506ea072c30384410d4a177c68583210c520c341528d0305162a0a21dc0410e1e1c340e58fc707d6405430385df0c521a3c34486931a2210ec67a501587d61c3c38681cb202a177c30586291b16409e3448cc2a02b1804302900d0c26403e3478c56a01b1a3c6c68d149f8f0de41b7900d201e408c7e382850546405434984ab189d40566c6812519c21bec6744fc7a046405464b8c430d2632642558fc71755408e308861318954056387870b202a4066313867ea02b363480a90191a56408637d8d30a0330c3405185e720fa32ca80acc4b1fde311a807c0410e1e1c340e583e90c0e177c305900ea0231a4c627500f8d1e363422b906508163454244869319ed4036806868919b94036344868f1a223fbc6618453200f1a4c67a4fff9942114c64c4ffd99aa32ec2138b5c9fe7179c2f28cc680fb18742f78f6100f93fbe2f3842520913f861cc81988a4f0bac29345bd807e16f27edc1ad05e131d61de8c749faf167c1dd81ac9037118440d4fd58172125a7e9c61d201d3f461768ddc9b7f0f240d64c598b0e126a5e6c3991799313600a8c4c965f0eec5974c35859e31625c9c2b507a1217628e86b32209069e1da81a68ceb0cec5c944e7875a36fa04dc57310b900de01b809a86ef039461a42db85b6139a126c67504990d961bb80090c9a0d9413f477f80ce1dfa7e5c5a1228938260388e089f5b18e47d64fb781be04227dac1b9037e214a5c3c1bf12f917de2fb8b869bab246c6ea88c69f63148c7a14fab837222727d3c5c90bae19927cbc1bf12dd3e2e1af83229ed30e1c5a14f678b22164c2c78a3a9ec7140417f4f5d8aba159c25d4f4380f2107a793c6310bbd35466a784251aa13bf676c84271dc53be63d883d09d33170c20f4e9786d20d7c17e4e8183963a02746c3eb1d1715742b384b49d0f0e5480c4139873a04e2741c13d06013a060e7827a9cfb016c3a44e778bee17ec17e4e739cd210222fcc5f9215939a61ce813500920662731c39d16b60bfc17e81cb166d141e0e585069cbb102c00785de9cab02d40124e078b9645320ebc5c303ad37fe1af873094c306e40e181bf12e111de23b8a609b631c2c1688db0976b01c40398bb49bab130c8904857873a06247bf885706f905fe05c817e9ba320c48844dcf9152442444648178b1e4482009c013102d37362c485be9b7f165c0a881a69acf118405d84d11f7d1e36885878d0e8135261e083269a370ea41d38a3c9a33037c75047d78362278a08cc1190fad344e3a08f850f810c662d483bb0631343e7c28716987f194c3104981987e260267ec3bd19f92f362c4819e96eb0d040fd840d05411a9e30081ea8c970e6482a431b868e192a133c3c916ea0aac0b24119846e0e645e683c90b5606b418d8bb11d42) (ReplayFast.packedGroup 6 0x1c340e58d07169e36a47f7842f16aa2d641f585df0c022d8434080cf894a2d92028c0af04460dd41b7831f00c61c3438580cf00a20ae45b640518e1a1c2c0288c61057318b415c405180a218b4185405180b20fac387870d0e16072c68385df0bc212cc3f682b900a2306a3f6c70d0e161fb2259c70d0e1612cc3f6c2b91a1512ce386870b0866332415cc5210dc9033e057822306ea0dbc18f80630572341c0678ffd09661b6e2168433196512ce031830d16a9033e25986db0fda2d745a080cf169d1fb60ba86db8e1a1c2c6078c1b180e300c81186e50a1a105c8368fee8573018c15c8b41083705d45fc42b980c60ae43138b6d061705d460d42b98c16018c25980af04460dd41b7831f0c660ae41858b39181e301c21690d108351b667ef90c88bdf41142818be6861b10840318b5d167210940b78b4f166a140c82242b98c16428c7af88070b86088c031870f0db6106c18682b90cbe05d45ae8b650d022d82186c60b21463d7c403822300c60c3420dcb39181e10b46c68c1d0dce3062186c30d084241ba186c55d06de106c1868b651a0610b47ed430d8e1619bc1868ae888372a0c186c6ef1a1a10b45b840af80c608ec31c80ae83eb33342138b70815f072c1ba836f063e018c11d85fb0de61c3c386855d0ac6341c2ef83eb0a561bfc381863f015e07d420d8ce9061a109c6018c93198e143c3ff430d96922ce4186850f1219106e5b68ce5084e3322209c30d06262ffa0facb411896109c623411d98862ffc64b87f5195102be2ae856307d614ac1ba836f063e1c2c484893d12861b0c6548c6100cb0c2c60d4063841e0884112806300ca104c0578fb903ea341c1ba836f063e1bbc36c811d191d07d636d84250bdd0476386870b0dca1bbc31381f4815f104c032806308420894110820f06ce0dbc38580af023a2e2420d8ce90f0b16dc365c3d50e75106e2128baa823b15742b1852b00820d9c1ba8607208a102c83284eb0a060bfc0f581a1023a32a460d816f17e504761b3837505fe0dbc18f811d18862ffc64b8bd70626143c55c8127135d0476811811d17f2312c5e88c5d061e143c1758ab8823b0c3408e8c191796301c2f282eb0d3a2074742411d9b561e143f6811d0a1e05bc5ef411d861a05bc55c86cb0d5e2fc2057c06f07d6104c03280630842089402083790ace0d9c1ba85630396106c5df842f1756181c20590650fe20bfc08e81eb004a02bc87b4bbf981605cc64c4bab980605cc64947f18c0e043220dc06f094a0fac1ba836f044a104c0318421044208a402083790ace0d9c2b181cb01ea03ec1ea8097004a047420d87f0975329845d2cba5036e06c44dd4ba5943a06f44bd441b86ce08841b7822507aa083c114870f0e1a1c2c0e5841b09aa177c39d86050e111fc638584d50a7a1cec28287088827018c2108225041e0dbc1ba806b0826208c1908523203241740b187f11eb92e7e2528cb6888f1a2467a44138442083c112806300ca10842098b9f208a14942818446973f01ac1b78375171214943f883211f3a2e7c2128c9702f22f7a5cfcc9302f22f6a209c36f06ea104c19080c102c6111c3f88b89971210a42178cb2971333442128cb68fe315741b780f51eb1111e811842100820de41b383750c0e4114205906509d60bfc0f580bb04fe193422987f1085233e42238fff177e313c5f18cf7061a1a7485182eb10391fc663787c58d263342209c4130db71bbc67444138842109421484131a0e17be3778ccc88271b6c31385c300820de41b3837501821bbc37582ff03d607d46358c7308a6104c13f44478bc617947f98cf708a634520fac6891a51019603182250442083c1148c9d18a601940fa8447061a121668586ef1a19111e6298cd51d0a1e04035806707c6072464e80410aba0dbc1ba844706421b6c36e8d071976108c67680f501f62eec7ac8b9102c2023401a8f94888f314c66a8e850f0a1e8c63b83cf066a05e416f8be7018210ee089852f028107d6114822503e7303c0b98c9c80cb08841148c77041e314c11281f300ca314c64e8c0f06160dd41b7831f06f210ec25882a503e910ee6298c9d181e0c2c1ba836f063e0de422341f38452083c6298225193a018c210822106f20dbc1ba88231a160c8418681f30876111e15181f598ee32741b3836f03e910ee0f98229041e314c1128c9d00c610844118d0b061a0dd41b78321044231dc1bc836709620a940fac3d5079e2a020f9c221045231dc1078c5300cb0a2c21d4063845201940f9806319a907ce03282290f8a083c6cf8c5280c7019411487c51ebe089464e820f18a6088463b8063181e1c3438581f517760a2402f85ef03e6406c305830718ae342a0fac229041e0884112806518ee0fac3e28f5f193a314c387856706f615742aa81cb0962340c30b828b03ea111c18686a51a15111e6818c770c021a1467f406380c61fc41858e7f19aa07cc21dd03f1a0501963e28fdf1ebe0894110820f175210ec0328e6b0c26111c5ff8b9f090a306c1868e8503ea301c14584b1182d12167dc8e61180d111e309848520c232a47dc8e61192d0196107843b0f8a3f7c5fc84472046312c0328414888f10ec2ae836f08963f6a21dc20f044208943e28ba9087620247c884470c16184c5c49022888f083c11082250f8a2ea47af870d0e16111c5d28e6b2146)) (q (ReplayFast.packedGroup 6 0x2d540338e7f16ca0bdc3138b6d20c22ce403888091f22179c212877f02261c0459a826b16d10bde0318d070e922d3a136c0a300c6014410f8b45023a033c4038f5f1cd62cc425880a300c62d94028821f168a1a2408e426b884a00e20e4c70f0d261a3c5ac802d16c1033e0518063019e2d3c3038051043e2d1408e86130e1e072428f8b610d2619742448b588393028c03180cf169e014410f8b45023a1084349868f16b21ba45b040cf80c6014410f80a3168a047430985e71fde18dc5aa842f0d12033c5ac40a3823a028c0e4842d00b23faa0fbc5e7086642320e4c11d00a2087c0e48d0703ee0d1c02741f783ee1a4c40241f798e6334431484468393014405187870eae047410f81c903ee10d40fcc433196d07de1368c6b0d2632da0e4c0510e02028c7af8807023a184c10f8ff3191231ac65984a5204d028e02c811d00a2087c0518435086610b41a381c918d6013c63941c99cd639fc0e4804f19661294661404f809e13fa0e4ccf519a212c45db404f809e0de41b381c88147047402881f701461bf4666802f03f1028e08e81f70146202c3ab826b04db00bc24e426b80b2014410f811d03ee09ac4038e7f1cd6330c5d784b11b3e32ca051cff3014509ae3098c6b005e179c0fc8c870c6e179c4048f91211a00e42758bd500960bd40a0811302e22ff20fcc5e70e1a0bdc30286bf09d60fec7c480a283ef0474028821f0e1e159c1bd855d0aaa072c1f4860703ee07e413586a519161c5464386fd191d09ae0fc8c6f2186321c303870d05ee3a4a0fccd0700b2201c7ef81f9190218a48648c6e83f33f4c405875700b2020401490bd16fd07de02c811d1cfe07dc80381f7023a341c02c80510c4e07e485090db178609ac347871504da0c2c090869317190c2e3498cf084db181c38782f703ba34545cc848f0cc909ae08e805903ee43440fccd070c521f120fbc0591cfe04747358d0703ee201c405875721b607e4314826b09562eca135c11d00b243440fb41f98c0e2e5c8678d9f19b907de02c8e7f1a0e013c08e8051044e1a3c0fb86270f6e34420fbc68f00b239fc7358d070c0e1c3c0fc862903ee00b400041f99a0e18cc37a8d1083ef1c54683804f0c663ecc25585011789072685e87b704fd047602882270e0a3432057c68b19d9014608e80508113018c04084211ffa05ec2f7405180a2018c5ae870316e10146057805100c618d411d8089023a2d045a7848716aa072402f8b310fda12c45b241c980c6121c5aa86130e1a1c2c0e488071ebe406c8518b6d060e316a0e4c063090e2d5403c85e70c26148c0e48b6d104a10843f6905d16c907265bd8822824b10b402d90d0823b05f40574089823a0724216805b0112049462e86fb18c50496683860b019b40cc6c640898392047468380630c6a08ec057805103ee189c3758d070c160d9c1ba80cd011213fc1368125085a07e43408d14819b10b4683860b0226140c822844f04d633d467b80cd0bca2edc038877e84d710b46cf88071b1a1a1c69041f7823a07242168d070c1602bc0fb90211a5607e66d08d8c83ef10b485841c9823a018c31a823b015e2d040e486fb16e107260338d0700c62da42f281f7208a13ac2818b3505d607245b6901b0d3a20720fbc0670842113c4128b5916da1a1c3138b648393189c0e4411d9a0e018c31a823b023a2d5431481c98fda2d9208ec0630c6a08ec0578d07096604746258cd900b2178c3408cdd0c4e33944128421208a140c0bd8bde823b341c314811d0fe204960bd8bee823b1a043f8817b17d502be03180af1926341c08e8c970c4618a411d81c9193904760578c931a0e047431c8c9c823b02bc6498d0700c62d2462180590c6a10b411d860b09663284868851e815f310c0578c97023a32740318b4900b21d2208ec063169202bc64b84271886088c633811d0c3e049208ecc6718860474092ce0d19490476387870b0cfe0a1409240af8e1e1c340e583eb015e32742fd8c84815f310c0e5805100c62d2402c80af19520fac31a823b023a18a40e4cca50d0212cc650411d8bce186c0318b4907c201640e4870f0e1a1c2c0e585df0c0218146508ca71e7e1a7440488070f763d7c32081f7194a0a1433f40af87d61c3c2b3870d06f615742aa870b104614a431686a508421b942f0863d060e07e464e405180c61c341b7870b06ea0c7c057822300a22d246218c9d17fe184c08e8ca904d60c2c6498d8b061a0ae464b430d8c2601644038f5f1fbe3a140a684168617341c3138ca5009e088c64e868719321a043db8ca084d710cc2168c93192e18b4683411d80c601445a48c4317fe02bc1118c9d06ce0dd48308f5f100e04741358421086610b46498c970fe213fc7b1904484d71c546538c6502da2f5a08ec0af0446014464e826d023a1a34650411d815e088c0288c9d18862ffc83087811f22018c5a4826d04d632845c0830b023a10b41868c96823b1b0408e830d861a1a04652430b8052178c8ab4051815e088c028830b083605d4607441b815e014420d84b306161a040ba8c1288370144057830b083612cc307805920363d7c4038175182e304c28f868d086610b41868c0689671c3c259430d8c52341c5cf430b8446018c5ae8b4116720c2c3f68b650c522d5418687f48fdb1c3c3408b61096709b4617430ba0c23d7c40380630e1e) (ReplayFast.packedGroup 6 0x2dc17b85250cca123c6b084ed1af5149608f820d12ae04b448187750aaa153c608858b073a06640bc81770bae172405b8665091e0bdc3808d5685ef047c1068957025a240c3ba839d03320fac07d82f6841b047c0bc85250c6a0fa41f785890a72142c49f87010df60832292c11f0a4a240c093812d1106255c2c49097125a0ccc1f783e90b12142c2eb85c9033637344a78665091e1c0437f8ef08a4b149404585e3125a0d0c19a893f023e16ec7c78fe112ae253c1f985288bc71494045893f023e06f4441839d1c2a253c2dd895707e60d1c0cc8529929e175c2e483e9016e199424781791db5149629285279106049c481833591060cd40de892d05962df2292c11f0bae17240bb852512ae04b4481839d1c2a253c0bc8199016e123c3328d770e0e355a292c177023e0fbc1f485890a1605e437f87011aa90cde1ca83368a3f072449f419b8b16066a1efc7c10ca220dc3e983de87b70b441e183da8a03354421684331da912ce1c68f7b0a390cde168833705fd12761688337076e0c7a247c65711b1121e20b81bd113912161dd8e6683eb131c49c409d813a3dd40c4818b066a14dc1f48ccb0312062c0118011027a2fd427688ad036221ea04ec3e9199a001c1b383750046004404e84eb09da2fdc8178140813b0fa40038c3b0e16008c00883ef090a142c29c852f090e04ec04e8943127a23d41748cad186a0d04484409d87d633a41f48ccd06ce108c0fa809d19f5121e003836706ea40ba242c00706ce0dd4242902f11f512160038c3b0046004416f82ed02822fda227c3ed07de34b4697856a888f175c2e483ed07d2124c24a82730cbd110e1e1867488373f242d74417836e06c443444158312161402a441199fe34443448c7c87f7194432988ce87f30eec86242b784ae0adc25743c592360fcc49043359f6a452a15bc797056d0c767b090b2861b19444a7420d87d60fa4106430b878a3d6217bc0ed1d350bd62c18f088573166c2b5407d84ae01f2136c433177109ae2eb85d10b92176c49b81f7120508367738edf084a3bd20fbc2c703ba09f20f2c8b50393134c04041258fa611e208ec5b50b623dd2040c3eb07da16a406f84b680ab1c2c2ce8f74805f10d42f3802f07f21ee402a84350101033e16f8334815f0e4432985730e2d02961cc848a8147190c64f865c813b03ec0cf408980b6432203dc0671049018e36d8b55084a2d3a02bcff716b210b4668405199aa32ec2118cec80531c3438582b8800f0de41b7837500c60144108820b041a001c21080890c62157c683805700f62d74218802919d901ee210855f0c620de41b78375086610bc0148b5880af10842af863106f20dbc1ba8b4f197610d465b80299f423ec4290809c800f00a4003805719a201441058c6f04223354387868f19b218043ca40578396014405186010052082c108805718ee31f46398681094a320202bc051042200a40e580a30c0218c403d80570aba0dbc2218fda80f736cc02bcced005b1a3c6784029800e01441058211039600a430280a3014a3352014c02900a208341058211039600b404486310146341c2f081e500f61a3465d8c0f005e11c402b90e280f701ec057804f019e1a3464e40cf8d2231ac6458c8717aa1a7429340af87d6044c012855d06de148c81e80e31eb10226014800700a2083401c402d8052001c028820d039600b430380a3007305f464b402d811200b40148051041a082c057860103ca078c6508cbf18fa345480688091f2207dc01c817509d62fac8188c12815f022400380510416072c05180a58d2631ba051c70f0e1a0fac7934089800e0144108870f0e1a072c66a8cff07d618c430085de805b0144108820b005a001c028820b0e1e159c1bd855d0aaa072c04486930c1e31bc6458c7d07d618043524089800e014410582110e1a31dc66a8cff0d160fac30089bf1a0500b6348868d18ed00a6003805104160844031870f0e1a072c5ae8b4516aa0fac31885df0c021a3c5b0400780c600a4028821116ba082c5a2802d0112201c7ef86110e1e1a3c5b086010cba07242358b4f000e4322044d0491fde17840e48b4e809f1494052402d80a20844031802916ba1044106820b06ce0dd421084251fee2d3c5ac804f208900a62088051041a082c108806306ce0dd40168029084210ac7fe904519da013e280850305fe013a014c051041608440168c7700b61044387870d01460fa430390091a06033c3e38759011200a45c890bd015d033e0518d070c16424a051c051042200b402d8411197600bc04487531fbe016c20a8619090902260288211041a022464e402d80a2082c387870d0c2210b405183e90c0e4024092870f0a3e0334067868919ea00b468840cf8e1e31f40168c72819b1a4c3438c80814710b402d8051041a028c6498fef005e4302051c05b0e92028c663817b02ea2f6c60185050ef90296386870b0c5e0c7437240a3885a184402d80cc80a3018c028811d01462d040678c47086600bc3808c5d0dee318438a880910163e443ab81f7007213ac5e8804b05ea050408980a517f1033e0518051023a087c6208693189e113c374900e81470474028821f00c6028c1a3826d04d62d3c0678ff7009e2d62067c0a300c60474067880704da2d5403386d884d7028c0318051043e2d1408e80cf100e3d7c7358b3104da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163400f84c1063216bc3fc88310372373a01dc5910b1e258200fc01f0bae17241f683e905ba01541f5902a803f0d740cb83c5003e13240fa401f86920fa41fd8fa71e16088c141803b0be60fac78f8415078a004400f8067043a085c6b88ec1084e016c68b8d97018a0e641ea83bb05e1019e1fd8fa707d23c2c11182830be6015479883eb1e3e10547558067044e08bc7608e7f0f023ea473c84111b2d089e11182cb0465088e02a83fb1f4e3cc41f58f1f07d23c2c20a83c50b92004411181eb044e08441148ec1072a3aac6b8828b084e447c47044158bae172433283fb00aa3cc479682cb08290f161f583e9078a022c22d44158d123b02208c0ed09710f1638185d70b9219841e283fb1e6d0f161ae819700aa0fac1f684b50b520f141ae81b9032d0f1626388a8813b15742aa83c50e061bfc04e43c58bae172432f83c50822015420a8d030d0a31da20ac0550d1e1a04640441180aa10421e2c41501ee0f12223c9390cae232220ac55d00aa29a21e2c0551d190d7602a83eb07da288c2d885b709690c361bc830c866b01541f683eb0b66382a185c429086a356a17ac57709b604b442e4267878206b204ec09d089d03ae1e2891481bb037418540819a1e449202ac08101d61c2c0118019066a167402a818b079206b408e826680ab130402a82f5082a0d7414f887486bb130417a81b111520a7e26284ec83271ccc2dc40558bae1724326865d0b06111c0048054810303ac0c98081053e105420b408181d60f242d580810046006413381ac81030d7404080eb0e4e121c2da829e890f1c2c7ba800507f60fb41f484930b6e0a7a1aec08106b9064e0758193053d0d762eb85c90cbd064e18c848f090e0d7404085d70b92008c00883e9003e04f432f8ffb0b0616cc06283fb1b2e37dc785819310ea21ec1f984ed8a760bc2247c73501d5121e075824f0a6e065a22cc3ed07d231621aec35d01d50206075808106bb105414f408181d60a7c07584d501020d7420bc417090e214a1aec2c906b90f6637b83d886bb0e5c78a4335832e093c07542dd8cbe124a075c5d10bae19fc16e83eb07da03ac2cd80e1096d0c36003827a81d7065c2e885d70cfe0b74075830d066a0ee41618f931f690cd61298196861b0b742eb85d10cfe065c075873b0e0a0ee416182a11f69018e0318ffc85bb175c2e8867f09aa065c7cc82530ba2175c33f8f9909aa065c16e83991f690b767678705223d03ae1f583ed0b5203ac25b42a187320f5214fc24f032d0a4606e8ea084d70e1c3e0424f9a32093c129c1c31f55093e0118735077a0a7c38585d70bb6007c0b38fb503120e647c983d905920d1412782dc841b10b46ae41e584ce36fa0cbc1e5052209ac4818197125a094c44183990046004439a8967071a1bec106819d028214e449f8197125a094c44182a11f1e253a150c2ad032e24b426281450cde0cd2106c903032e24b41298883041a175c2e480230022162c2c4865d061a255c0a086b31bf90a461358903032e24b41298883073232ac48982cf065e0a4439a8967107a30d44ab852f12b90a460cb9029125909ae0cb892d03ca1cd44b38253110616ec4ab8345073208342eb85d10b92008c00c801107d2007c0bf911f183e197418688eb0cfe19bc7898ef71bf60fcc0b9817d127e394c6bc853508b202042e641e589da065e0cb81bd110617bc481839d02fe0ab42eb85d10b92176c32e82b5056624dc47580b71ef9065e1ae83870bde240c0de81b7110622d41ce85bb12ae15dc0bf8291032e0a8412881e50a7a35bc48983a306620f443d888310e2e193413541e5836e0792150c0110046007c00c81bd110617bc481839d02fe307c2dd89570aee06dc45a835d041a175c2e488d90cca123c8848835106e1f743e9851f07d60fa41f98f1109e23c0c2148c00832f0044011801f0032307c10685d70b920fac1f48197016e19942478df91be6375c6f5842501f203f422d893e85230044011801f003206f444185ef12060e740bf8c1f079606dc14888b5070e16fc2f1819f11b2123c4b3809922120ea441b883b0f1e1d44628913107a208fc475833101ba0b04150891286bb17bc481802300220d740de88830b76162c05c882886bb0c340088023003e006460f86350af60e1c38b88370e9a0f2c34d84c101020d7445a45ef8bde06f444145ef85be08342eb85c90046006400885db003e17bc4ab86bf0d660504294819b0cca307c2478dfc8bdf06dc45a85a9031216242f3cf7506de0c9a2f1c70b17b114062808efd1aa914a60118011073e02dc293cdcd02820662292c8011cbd13b6511892c827302e409c4335857e23aa129c34904a623ac19a8191059613b42e4801111b208342eb80230cbe0ac4329813b1bad13b62bf833512060e2c10684ed013206543b6883b01761f044a744ed85960f741cb82cb04a623ac39a89670cde0f5472f83bb0c9a22d48028f8522490956268810a84a7094c4f6896684a7094c161902884a70cd4481838b030208342eb85c900220afc2768913059e0ebc1a48e0f0cbe23640f5857f1ede194c41788390f4a1d3c0ca825504a639c2276c2bf07721724008833d03f60f54707836103d60c843768234866b064419a42f784820ac43ae420d8a4e047c2eb85c907d205dc1068957025a240c1ce87750332153c2aa858b1822) (ReplayFast.packedGroup 6 0x3fd417482ed17ad00de01781f3202a07241298007046a31dc64e83cf06de0d9c1ea803f000e30c41bc855d0aaa00dc10180fb01ea2e4413c819f1eb2095c4c281b113b1080e65d8c77193a0f3c1b7836707aa001c61883790ace1554676820301da2e4413c849504ae11cc52c4203993a15741b783751776080c7ac80510abe14842918d0b0646303c187901e806f31dc64e83cf06de0d9c1ea800718620dd401b90a905fa291c16e825904a107260038c9d04a6048c11a806d000e30c41738be7007e0b7c16e80ed01f60724089827a85bb0d9c2aa819f0cc609ee0b98c0e84a7001c11e41f3805e07cc64e817d16b907ce017802703e608542ae836f0e160dd407982cb1eb21cec29981630dde0c820f9c02f03e509467e08cfe849f03ac3eb898c84870dbc19382f083f315741b7820280b301647a241d78486193c66b87a4834b069421a842f169d06960fc8b58821b001c2f485e5187103366e887b080a32e24028407b98ee31cc2148c6e805b0ab4066802c806f001c1bc836704f23f04186402f8e0a009e017807b0dee009c674803716e210b400387c3187500de698807b021a069410c8036834b08ac03d4037804e33a4631807b000e30ec64781a5006e33343498cfb01f62e6c73d84ae806f01ac0038c3b0bd2419469787150efe20240898fa9006e2fda0d2c02719d210942148ccd19f6114c3478d1e821b34c40138ce900f6001c61d837906ce15741b783750ac63074295850f021a318c19487f5062610942148ccd19f608ac2298c8f04f6347c12c8a52821b086403d402780f6009c3838d0c804f01ec086802719f610d41eb8b70804f009c2528d29034a1c3c3408daf1a3d06962448252821b15741b7810d1fb500de0038c3b006e1c04697410d804e0b74698807b000e30ec7d885c30e0204346978bf70e2a3ebc01b40278aba0dbc1e28027094e080a013c027005f0d74686402799f6009c3498c8e804f33ec1e281a517360cd45b88ccd00f608b4686802708d600bc5e48687096234a2013c2dd1a6201ec1098c63045a34341e28ccd004e11c468f827303ae3ec46d48c1c804f001c61d802704a2194c2e28d1e834b33ec666800718761c3c2b38555013211cc0d28495004e09441278664866b01ec19a8d0d06ca33ec1ebc6930456323a1b2c36500f50f16666807b06ba3434219842f16e233ec1b2c4a51a5208ac3448c8e86bb1c1c03d4335846201ea16ec6f700f701ec5b8817d195901ee656836f06ea01ec19a82dd0de608741904335800e30ec17486ff1a5d0b7603d8007195a0d9c1ba86ff05fa00443798d310e1e0dd42b1821d1f5a0fc4631407b9a1a0cd47dc8ce900f6323c16e835c866b34340038c3b195a01ec1b3836f07ae0dd4698870920ca333419a836506460f143aa8ce90c623ec21e2c00718760b7c1738bf7007e14148184365a0ca33340038c3b191e0de43868367078a2fdc01f850506ca0b7c35f81410bfa044c68f827b183a09641878333149d0d960038c3b191e0de41b78364878b001c61d8c8f06f20dbc17383658eaa33a43df8fa106bb1a4c67d4335800e01ec11a42dd85ba3ea44048fef0d1e33342298d1e85bb001c61d90b301f62e6a154c55d06de3f6a141c0070469094e3408d1e80f703fc656800718760dbc1ba8253045e34342f482831a62183c31b88071ebe0854631832100f620948308ce900be307480c8bc885070a0c10a8c628507001c61d85e90c2618dc40488071f523d7c7e68dab17ee3074089806b10461dfc674425399f608bc6868429085e33a46668fb920ca1c220d2cccd1a3e001c61d83790ace0d9c2aa8b9b0502126c12e847681c700442c2859b01c606941b78367035a1594001819c834b004426784610b0a06242cd856b034a02fc07381171eee0d7c0ce41a58b0a062424c8495034a3a7a102c499034a3f3a023c011077e09141688f6b167e063c1b28047004a2ed4102424f8b8a17fc24a4227802202ac72a4223802202c47c141c9802216f401280a70275065e0088601137d0476006904e81d706e40df896880b71f743e84019848a0af415440118022065c0e180188077132400fc41b0e810066008819700320724210853d049e007c49089350ade164426485af0fee3d4c3a088df04a6008e2d280dc803300440cb824f039214bc01d85d70b9200646e680230172197c22c40238386007c6ea40198022016c0cb4011866a00442cf818b0bcd004600f8417003e04740e48533124e22740a580230032058429b84210bae172400883e90b0a439441488c70172246c07586650cae38e208ec1c90a6e007c2eb85c9004600441f48417031216148728829017219940db88ad115222341f98657197e047478c41f58b3a1caa0e4c01f03ea065c12981c9003e070c48a41f5803e175c2e48023002214ec29b891505e206f40c5879b0b3e21bc19a88e121ca20a47ba88c901720dbc15784470cca3dc40778c7c80b7007c0e181bf10d1007e1ae819700b6007c2eb85c9016e3e3c294865d03ed03c61d98ff8813b16443a04067816e09e200fc01f06ba065c02dc3191f69015615f82a0803f0b2c1ae805b0732007c02a83eb0046006400883ed07de32ac033831902be027425f80f11fc2050429e8345219614aa04ec5a10a79019e269801e80b7062404e85891eea3e3c1ae81970ae6)) (q (ReplayFast.packedGroup 6 0x4f41af83ed039a073c0c2c8a3080100760078017003a06141a381230dfe094a0c2c25907da04ec20b8185038623fa0c2c1850bb2172c32f81c30666235415a83e91d6506160e681c503960cac1a081c3036e2354426890f11620e8c1678cb90892239c1e882410f5e1ec43d28831030a061c6418c3d1842075c35886af03aa07ba208c2cf107909662e585dd0d7e113c09186f90c7e10442ec85d30b961774284819b04b110462ec85cb0cbe10442688fd488230fb409d8410889f0fb409d86fd089e02e4208c1c31c0e23544728410889f172c2ee86bf0b12067c1af81c3036e0c9c458444991aa0abc4734447828e144a20bc381070622fa209c2410cde07c211bc6f7046d0f5e1eb8412882b230c19888c0882723b4199890488230ad4768440187f622ec15a88dc87f70ac415988c287e3194c32888ca87db0d2484c812287d3194c46a43df87be070c0df886487bf21fc0de89288023160c0084355945204ee09d83e90b0a003c0108537028206741cf837f1052026429d853306aa22fc46882f511a50d560cd8653056a0f7c19983550a3a1f044a24355906e20ec3c7875118a20d541e843df91f223cc47b84c507e60f7a1f4c13b11de439446186530a6e14cc48e8621124504ee007802102760fb41f88865066606dc427879b10b20e9415984b30a6e0fa21f8c5d90ba6072c09381bd036222643cd88dd03ca0fbc33f866f1c06374c38286fb1bc60ba470041e58e6607921f7c931037a22121f6c8ef037a217a0f2c0170042167c0f243eb8bb2172c7a5839f0cba3a021f4c1bd10ed0f5e197833111dd04f6007802103a2072c17e82fb0d7a04f218bc2cf062d01c603880791d350f161e28d411c5a05ec6e143c5878a34d40ba8ddc878b05bc0b68d5280bb168420c805c86fb15dc3b343758b3e0a0a1b2c0df1b950d762ba8c04832716740c94335855e3fa215fc3b9057e3d4202ac3b900a90ca626088208023166c008400381a2000a151c3990b0a1584151819c81133d645d8808880ab0d2402a431f8036005412942a39fae0bb42b4419785ca1c62072c24505463df40cb8278815b091405680e508cd0c4e2ce8737077a1cb2187c5a30e5509d633b8671005d09a6134827506f909ce2aa865d0cbe09cc7e7427184e23dfa176c08f008a000a175cf5905bb0d7c0cf42a98dae112214dc6430c5200ba05fc401017e1252071c4cf031211842cd85830a7614cc01380e30ad63dc43338dcb02360f04606429989b6163c28942838b06004626c85b88007004400140a58022029213dc011165d09660088e5c84a70044731424380222d6a103c01110ad080e0088b3682b300440ac41f980221b7a0f9c011040d076e0088c288393004433941a580221192074c01101d1039e00880e68287004442a410d80222062044c011091501ee008814280cb00443bd406380223d3a02bc0111f35014600890f8809f004470440378022435a017c0110bbd00960088024805b168c0ed4029808601bc220841f0d4603242054027804e00bc01b802d048600a431a8007009e03fc11a404f800e00bc01b802d17a500e62818e048053159c2ae836f06ea00e401488231f620c843149019097500a637d803906de0dd418f80290c6a013c6218c61189e2fe421a830f00a22d02027c03906de0dd418f80290c6a013c0d28051082601946544051800e0dd41b382fd0aba0dbc0d6831f0aaa01440e4823501f20b2c0cf8ba90a6e04fa027c00706ea0d9c17e836f063e00a42ae81ad009e104c02881c90a061d0c0bf813e80a327e411a81b705962ad2027cca902e6306a01cc03900ae18d402880430ace155438580f905961cec29b90f10932102201cc635050500b601b8635005e001c01c823d007200b414c8027005e00dc387870b17820b7400381f901da013c5bf8c2518de00cc2f4904910123ea40ec86fb03e5013e0fc8689000e337461b85e9209220247d490b301da2e5a01cc215005e00e40168027006e0b7437d82a9009e001c0318c97185a33846728bdf04f61c52031c10d000e412440488071f523f7c0448b3d16923f3459a4039804e00bc003836706ea085401c86fb05f900e6013802f006e0a6401c86fb05ba001c0318c2702fa2cf2031c06304b2080c03d8e7d169101ee174817d16d1018e0318c970eaa324a031c17d16aa1d545a7403986de0dd40268503215a170c7dd801502263e7c3778322805b009c017803705ba18d400383670aba0dd42b1802d042a015c03186fb0b6e0bf437782ed00f610b401c407b969205e459a402d84a60a64013802f006e0b7431a870f0e160a6c2db853700f601445e08fed0bfe00b214dc367005e0dbc1ea80270e161cea129c02f04a600da14cc027005e0b742b3855d05d60a6c14c430d89b615dc42e42ed8a063eec29e81130a550bae013802f05d60bb4013802f05ba3a2a176c36706de1c2c3c242eb805e07ec01382dd0ffa00bc013856706ce15741b7870b0f0a12da16ec36706de1c2c1ba86310abe3ec429083230f7e0b7414d85330d950b9e021840885bb0dd42af852106de18c47d883230f7e0de41b7870b0a66446415f873a84a718d4129427b9f5e3f3212ccce105d2325a128ca4b134a027c566420399260ba46634037806e1c0c01341f3800e319c61282e9190d072600381c9184e30e41758bce8393) (ReplayFast.packedGroup 6 0x3340d1829e819b0fac2cf81bd0a760f841f286510af60e1c3e088370fa611e424084c5013221b42c280cc87d714ec1f083e5114213141f4c3870af60fa20edc585073e1dac0ed819c87d3194487587c087bf09ec3f2851287af442432b88370fa612021aacd1911350c463f287db09e10c262cf85850b710a762cb818307ce0f941be829c85db073408342a380de007214ec7e505010a6e328900485030f9c1f1814b0a2509ee1f283e70ecd09d62678dc684e301d44164259839a36b404b42278b3e05640d642018c7207747a684170402092435c802084470e0c5c94203873e067a0fac73303e907e640888131ea620c418841f38b36133c84841d98c8619120c7c6b503b1003e007818e8007003c00141db801e0bb20ebc00f0535074600782748113003c04440e3801e038a0e7c00f0545011e0078046839b003c11141cb801e089a052c00f01490726007827a838b003c1014159801e05620d2c00f03f1061600781f28277003c0ed4123801e0722086c00f034903a600780e881cf003c073407b801e0432032c00f00f5018e007806480af003c8ac4051801e018a027c00f00ad00de0078050805f003c0274025801e00da010c00f005d00760078024802f153c0d6400f8276005c00e81d7001e073c0e580671972100200ec00f039e04ec0e580670042005c0eb8123001e17642e5801d1186197c3c441238b5a075c68c873a80530ecc42240218276008400781cd03a2072c1aa83e9073a0bf437f82348043075c494800f07d6007200bc02109aa04ec00b80210b0a064a010c1d70051005e09d81d7001e07440e58017038a0e741a3812305f9005e2e585d9001e04ec1f5865f03ae005c010801d1132230c3298ed1080206141df815f120a052472b402984e200a209dc13b04b2075e00783ec827b16047fd413b801e0fb40078cb9027623741ef835503ae0fa409e839b07f612dc2574271838622c40db802884c70e740bf405f84822fa2007c00f00be0b2c2ec85cb058e197c139801107bd079605c858b0b52033606f82ea80bf0b2c007827100be443416082ad0bb2172c0e6865d05020fc475880cd013203bc2578dc1070e137c25a828f04c6122c3c7883719d5033600782cb04e2017c066837f06be172c2ec865d0502443415681e50b4e1cbc14e8669122e14140a2429d855a0b2c007827100be172c2ec865d05020fc468e81cb1d4a3674066837f073a06dc44c88890926224425f883b04ba1eca066c5cb0bb219740e6828107e23ac468e84ed03120ab47bf8561033e0e842b682c103ca123c01480cd038622c2066c38709be12d40dd8ceb04820334184890e83cb0fc42e585d90cba174c33f8f4103ca137c3378963037622da140c1cf039602dc242405f8bb2174c2e581cd039e072c0d180df1f323464193867f06be197402f83f1016e0a0202fceb11b823d0402f86170526404a138c2cb04e109ce26880b916cd003e00787030e0a141a138c2c702760ab425b82c1095d00a644c81b91251003e2ec85cb001e197416583d7001e0b2c07c80f301fe17642e985cb081600a41398fcf0d52197c14e82708817199c2d3859b0e7500a62e985cb00521104013400f81f203cc07f85d30b96003c86a84970aaa155c0148e9a801f0b2c00783d78316062412c400f858e0b2c1f8848906be0c9c12c835f01e603fc2e98017073a07142d3808b001e12e439886d5083d003e11580ff039a0744392832107ae3bac19385cb039a003c0e88725011608ac117832108160bc41eb8edb085e3bc2244c0f901e603fc2ec85d30936067c354829d0911126e16580f301fe17642e985091efe0a7424d82588a130dbc19382588a0b24a4263891689db172c2ec866107e2347a26fc88f0376239a25fc3a5074e223a25bc8c310ca027c48b40cd874e06ec1e880cd129512d644481bb11a912be46e88c3122e09041c88657209a442224dc365002e008425c8523107d12661c891090cae3cea249c8a522122222247c70b07863dfa245c573104d12262aa85571efd04f609e8354890f15cc7ad851c86130c244174485873e0a02020c23b008208d223bc0c90abd11c636882d9064511ae26f881a88cf195c62242dd835606a42a782dc82cb0034005816483e70cec0f94269800e09a205fc58b017d11961ca848484db10bc1364459865e30d2227c3bf08b10f6e158844e863f003418f435986760f6a0d3c599034d050e1b5814285531ccc15442e587120b9212ec25d19e50d4e1a9835883e70efc0f941a58b42069222cc2c12235114e2fa8cde889f0e445a3410d86760432224c5bb1ce5105e2fa85f682870de40a1418f89a203246e4818f031a10741138025080a3f7220ac46109a21d921f7c3bd0e6a0aaa001d07900063a82033c39f00cd0fa61a3835486eb4174333425984b206f40db884e84b3292443241ef89ee39b20f2c8dd0cde24c209dc1bd027506160e681cf055a06120eac59f0359061e06f883e82770e1c1e581d50276061c0db884f0f36079442c83ef0cde075c4388145098a14ec43541d7801e00840e583750e0a14dc37d8e82830f061c1cd8347027907561e583de838b04ec39d4187855a007600e83ed030e04ec1ef41238df21bf40914187803a0d1c09181870e0617642e5813d0cbe0d7c1f681cd1d6a3b440e286f31f7907163298414830f))) (q (q (ReplayFast.packedGroup 6 0x52c1ef892b1f1a02e4097c57b1299013e06685bb12021624027845912220f040cd8137026603440d48f59069e05642ad825881a3035c068404f819a25342bd80cd0b7624041c6859507c20f9c1f183e51b9a235c32b804f12560ea41999109105e20d441b883b0fc612243cc87d30ea2144c1ad848107a205ac12b82ee809f16241f083e707c60f947c69097077602640538481009e1f3406b87e3088e06a2044c3990776022202dc0cd053a073c14c8881116604bc0668311129a15dc02d854f0aaa0cdc1f88900866f13ac81a83e107ce0e747348449204a0cdc3ec84f1023e0c0c0cc836906e2029c5d88206866f16541f383e30fc612242898171080d016e2bb80cd07c20f9c1f285bf11ae195c3108901073a1dd40cf811f013213c402d8480862303340bf839d05ea2402097c1cf0622143427583370b2a0f841f38577025d0cde06683e107c632bc5a5844b0a790c460e785770b2a0f841f383e302e205dc18885128533073c275850d019a0f841f18337081632bc29e844b05322d2a205c4eb0a1a033429e81cf066e0f8c20382998ade0f841f383e302e205dc1888298880f10f422b8b5087b301bc74c86a286ab01bc82e42678b52099a19bc56f0b2a0f841f3812f89120f7c3ec812e86530eec00b909683b715bc1f083e71fc2047c2788d470b5d073e14e80cd07c20f940ed88b310a2163c0e1856f11363e3c45381cf21d2033426388b2839f0f841f383e30f9a1f443f187dd039d0c4e0e188668233119408c41db819a076c68c896483b7070c68c83191265073e289812f82d613c2066c1db0a660ca40e7812f019a257c43e8313077a0d52066c12f039e0ca406681db07b20cdc44385850e8e425c04c811f091e0f841f383e508150cde19481db06260ef419b83558dee445219bc1db019a0c4c360812f06520f6429d83e107ce0f8c1f2886d0aee0044439865108f21f343e887e30f921f7428b843702da13c2097c3370a66076c0e7895f07b215e419480cd07c20f9c1f280111292194423c87d119fa1f7447e812f09e10cde19b859702960f642bc818107bd0cde1ec8579039e0ca406681db07c20f9c1f183e5066e0d5445c83130d820044453865108f21f343f1814d0a2d0cde0ed8319066d0d5618c81da866f073c0ed88b9112a167463d41cf83b60f641f083e706aa16540e781810af212243ec8407090a09ec27884ef028e1b0c08f812f0d563f5c44a83371125101e0d881cf865200441aa81db07b2101c43981cf053a229a203c47b06aa16540ed83d907c20f9c203818309161f343e887e30fba124c2c290ff212d124e0ed83e707c621442238fd6891703341f083e521d1101e1aa8595019a101a23dc3290ada3fea1aac32903b60f64299835510fa124c23d8575091511ee29981db039e22bc0c1874701320ca406683e107ce0f943d487d308f6122e008894886ab0d540c08329019a14cc008840712910d5629984af03b50ca639c81da819b076c39c80cd0ada0ca2066c1db0e721304299853b019a24ec24d8941091614cc29d893b0b2a16141aa886c893714cc29d80cd127613040ed831316361b042c2886d030209ec2cb83191141033626080cd1041122e2dc859f0b1a076c1ec83e107ce0f8c1aa848b212e0e6408f8f3509e21f643f184890a22060c3618894891721440c1849a86ab0f641f083e707ca060424540cd86aa160c25a80cd0b0a0fec0ed84c512a20c4c360827b0b2e105a25ac533098a25221aac0cd0b0a0fec0ed853306aa1654257c599063222ba1aac1db07b214cc1f083e707ca15343ee84f106aa051c7eb84af10fa052c42844af87b20f9c1f083e5091715343ee812909e10d561ec8533090a04a443e41db819a14cc49281db10ce06041ec857902520f841f384f10fb21224499829d06a912261f383e50b2a1e9a0edc3d907c20f9c25781db0fca1f6c140c57709e1076e29980cd124a076c499859507ce0f8c14085131136051c0a6859f0911076e25783d9019a0f841f3848b113641ec75081db118a15dc1c884f10fba20d47b644af8b0a0f64066811f025a1dd4478448b87b214cc066829d12490f66066848b0a6e0f6224dc14b07bd123e008895084f70f9c1f1827a87b314cc247895907b221e42bf818112a60aa4485814d07be165c455856920b63f5a1ecc48f073214dc4ac83130e6e0ef41ec448f819a122c24784d5093614dc43c449b8e72161441044978af60f7a249c5330b2a166443e81cf115d123e24781810a6614dc4a98595036222ac7eb81470afe0f7a247c0cd091714dc48f448984ce241a242c59507bd105e18c88a6881715d423d805b09e1101e1f083e707ca15ec3288e7487f706040c183ed90ce0c6442843df87ce0f8c1ef40d181a2013c0cd40cd87f60fb40668407037a21ca203c58309b2064c0de888687db0fec1f383e3036e06f4428879b0a66216c43e8b730b2a210c1f6874b0a210fb643e86c307d90fee29b80cd07f6251c0bf81b706be0c9c45543fb819a0fec20381b7114d101e1fd817f073a15dc0db83f111250fee3c18533019a0fec4a48577080305fc1f8839d11f90fee3cd90e5019a0794466895111c62dcc2bb86531ed221021f8c3e107ce14743598ff084f709ec73243ed9a92218a1f5c409080e002c74c43e99cb613c2066c0cd053f0f841f283e8819b) (ReplayFast.packedGroup 6 0x6aa099c5a50352119c099805101ce080a242cb0d06ea2b1a240c9bd1a322ea223dc4d3172911d606d913488cf0e7409a819888cb06e450b42039eb20dac10182ea888f1b3c35d8020887b1c14381823483af40ec0eb44378c86187c33f43038bfa0c0a20dc2e91fa110662d18b6a882f09fc1f3865c8823106474d440b88a642fa203c5c31b69100675f83ff1e5a1a2479843ff8d0a1a3c79743fb831a3e921fccd9b04f90fc60ee8b2d1ef10fb68788fce87d30f9c13f81d90cb90f9e13f860104f102f626e80bc87cb1bbc2954095812a15aa1f1c3a90746284a18dc6cf063607420f4c1e90d7618ec1ff43e1895a14621efc18d1845030e0d081890b16030c230820487af196c32c802086a30d441be42ff8df61c1417f43bb8dce1bc417f420d93fa09b41068efe8407154c04b40bd873e15442728203033a02f40a043b784f209f42fa8d7c86eb0cbc208435b813a131c20d4357802a002c0a0434f809607aa19bcf9915290ca616b801c862f0efc51343138cd207ca188c5c71d2907c6337824103e220ba113c3a9044d0bbe50186b314650a7e14f866d0c1e1a6215dcf6f2096200a00bc2bb002d0b96328865314d5045e08b8fba85bb15dc67542d987520e9c51d42d586ea111200bc0170b810aee00b8744853f005c363429d8abe0a9a14cc4f710350a5e0fe90f11f450a062bb86b30e3109ee1c8880c84d341ac3a18e9e808b0e740224259906233ac7f3854305c9089e1d28ab083b70ef439a8e6681cb3df413c80e505b209a2047c591102901162c28561033a01141e08227011e3dc20e7c399202d07261a282a082bb0edc19e82a0826f1ccc0b3412f85763b0a066c3870566051205fc0bf0041005e00b81bf01990466268909e819b033408c892b037a005a08cc0cd002e0c640d888b281bb118426640bf89c60b5202ec58b09ae062423085a100ba02fc2b580d501b6139400e40d781ce3d62048c7351445000e1e4800280d3169426e8589031206ac7ac82eb00a20dbc048405b848200a200bc017026e046402d806881a3169407381ab039e0baa02dc0dd00b606e42b983e107ca3e3c06b8fe1013202dc05880d081af3e3c2b983e107ca035c04c8045016e034605381c901a1035e7c784171f1a162408f859107c60c6445581db04b209ec26187dd06a20bc441a841908ea2e1202dc1b901ba04bc02d81c3113623c42d2839d035205fc48c80d7033e06642a981350531035e2b98099016e035c462412f825e070c48f412f8a5e037606e81b9115d037618c81c3124901a608c8137002e03344ad80cd01ba24ac0ae88d700d20c644594069819a0f841f383e5030616647c7894d025e195c3d387cd090202647c68fe10b12047c034415d819a03744958f4b02ba22cc0c185991b9a02dc4ed806882bb03342d283f9077602240d6895502aa3d2c09780cd07e2057448040dd819a06dc14088b30b4a0374474829711ae0e7c6e680b70b7e25540cc855300b624040988bad0533039c0998f5900a20dac04b4297870e0ea406682af07a21ec4418910903ca2532034c0cd07c20f9c1f2895500d20fa2140c0cd066206dc4888d6f116509ee1f383e50aee396c12cc3e107ce0a020e7c0a700a105765d680e6823304dc00b80cd04b2057408c895b07de24aa08cc1cf124a1cd40dc8119115d073e1f7857307ce0f9468c889b0306164c3d387f7105e16bc05784c7118a3d2c48c415d819a073c4ad80cd02ba06dc459415d8daa0e1c066907b101e05740118ea10cd2244441988e9018e0cc41598fe90f5e1ec43c88831052e1f04120894d1e96235a0e7c1cf098e0a7a0e7c1bb0ae6073c68c88a70a5e22ac1f882631125073e4a488af039e10044a94259826e09644a880cd12ca15cc1f083e707ca09ec49983191172060c2c987a90a9a1f4c3ee82991f1a3f842c4811f09e2256214cc0cd12ca15cc1f083e5013202dc240865711b509ee06681c312c9099e88482af1a0109660668965026e3e3c49981bb03ca22e20d4c4e502aa04c48344125824a1f7a09bc0cd110204dc0d481b910a106a60d183ec826f03340e18880825f03342b9812e80d3033403489550aea2532099c0e705b9035e1f083e507ad034644583d7114d029641b910880d315bc2b8894680b715dc1f8404f81ae0d3a00bc0d10296005c428814d10c60f045b74017809e034402d814b029a005c0e181471136099c48340178732052c0a38017033a162419488aa802f052c7c780171156229c2c48dcd1f1a222c04c83e1098e119a00bc1470296005c1cc814d0776421c0d680690a9e02947c6890b01de32aa00bc399026e0114455819f0776005a034c147002a01d403980690266050424e890a826705c41f083e30a06356a068c05b009e06a409983e307ce163c289874b0ff61f9441887cf03860f841f280d11156226c2c485731f1e37347c688a71116026432b848081a3163c18c891f0b7615cc6e688f10b5e23141c684c122121c5c48c864d02fe02e4068835f16ae3d620e7c0d11d4106a6099831310a215cc0d488870b560f8c1f3858f0a261fac3d0873517f631d443186c104f60d5c18b846510c106a61e583fb090904ce2c781830ae60f7a027c05b019a22044aa804f12ca34644598183036e165c0a5892b073203340bf84971299013e2ca8589019a013c4598183036e)) (q (ReplayFast.packedGroup 6 0x53400c42ef90861d2c7b94203823a40c20e7c14d029628220aec14d0d863dca0a0c32506420b5c0b040178386005a017c39f016e00ba00bc0171a32007c0dc814102ba286c2c784c70821057600b81db003e005c0ae858f0372073c2638816839f15c410189d682bb076c0dc89e108ea19542639109106a20e43ee87d50ae216bc23d854501323f845e6811f14660bbc279412b825640720a0c14106a2007c00b81cf175a0e6c0dc8571016e06640018a1b0b1e131c0ae85ae86a305040dc8017039e005c00f8dcd1a3227ec50d82f51431073e0df871b0741050600b801f03b605040e74203898e3d6c62f41cf863206e42b884750b1e131c7ad846a805f41ec7508165005e06620aec7f9106215c432887110d560d1c1014141877a0b240e74111872e0b2439a8c90802f070c00b4053a062326c0a0404787f6050200cc6c30a29005e00f80470032057455e84c706b6005c8908a5e802f2af45888365028e0c9c1af8d4915c2037c2b884c70b5e1fe441887db0fee1f8c49780b71b9a0d440cc8b0d0a96117422f86510f821c4408f8fc30e7e13c41a686ad00a61b14088801686a320c46e68b0d0f82136c1a8435b808e00640ae83378372287a0aec319003e3d9c2b884c70b5e1fe441881b906fe06e424240198ae2007c2c8815d0032121c26383370b5e1fdc7a9809d08a211e219bc35b066d121e2c88571098e121c0dc85af14122e8c3fb401982ba011c6a485910ae2131c0dc85af0fee3d4c04e89eb01c2006420844878372286a0aec0470372121c18c85910ae2131c24585af0fee3d4c04e815c8917007c1ad805513e5121e044804682bb114402a89e881130b2c0ae407b8732122a023c04700f60c640df89bc80f702242c780470ae20c640df84c70b5e1fdc7a9845100f511e67cc8a808113007c04481bf1371022618c80478112007c7b3847514c215c40dc81bf098e16bc3fb87f91ea620c4023809d08f225aa23fc2c3195511e61618d3b08d711ac3e04475837e06e44bc41ab8356030408043e99f32264a056c45912dd01ee6a489a8808f06e4228896e804701ec1bd8046803f070c00f80ad07d206e40118a16870b0e0c1c2898687d30fa402a801e87d302b400f8023014502b600f8f99038602b2150c39f016e0af47be865d073e091405b83e681cb091403340ad854206e423a801f2266007c52b852f1432168407084c70822121c1cf8245016e0af405689fb07d2066420e81c480330efc0c4839f048a02dc15e80e500310ca61a082c103f6022c63f40d981a60364194447585422982023c33b008d104689089d88543007c02a83ef003e16b40df81b912fa16442638cb12242093a044c1bf037225f201ec107021200f4062401f803e0fbc04440a3837e06e44ba408f859e15245f64089803e023c15080a3037e06e44ca89ef014e16946b78a7901122a141ba8aa08543023c00f81bf0372273451880a70b4a35bc568808915de0dd459040a3803e0c6400f808f037e06e44ba8591013a210442388310faa15cc05789dd0b5e0a84208408f803e023c05181bf037226744fb80a70b4a35bc53f8089151a0dd455640a3803e0c6404781b9098e1644051912113a9028e0dc808f003e06fc4b583990592373465589f113d20dd405189e68543134c16480b70116042a051c0b71fc216fc2a982c9175a0d1429281310542028c1b58f4908ea0072047c01f06320d6c0478479003d11ee2b887d50f5a11fa23cc1b9098e15c4328837f13ca12141208133056220dc334878f0fa6200c04c8bcd1f1a28dc2a991210a8e11e41f9847b05e10dfe1cc82c9016e3734655837f091d0d6e2c8857106b50dfe1a28fd90541023e00f8319037206fc2d6897d098e19442c883b3013a19bc689808f026621041bf846b055a093c4188f5103ba0d0c7f283691779123e51b8a0706ea284a245c2c9195512268188198890b44244f2446b872611aa03bc07702bd1206041810888d70e344b6444185963d4200fc1c3003d10462648a2084030d1c10041d7a0e2075a1ffc69107fd0fde0c48ce680bf0ac402f43e38e1a11aa1d3c3a707c50f6622083d883b70e540ed40478736011a1facf9d0a5503461d283a9154d007e00f80d107ea132457b43f5898e007a068c01f01a206e42638a1681a3007c26081bf098e26d42d280df06ca10441758155016203421f8c1bf13650e862d68480866b3d240e2401787ee0fd400b429f89a62d7a133c33100d1080e16383f0828b04a4560401f8386007a092c383066901a61c38266803f01a453081b913d6285c2b8812514ae007c50f4125942e15c42d0850d0daa14bc50c8651028a151c2a2854904060e7c05b8199023e14d450a83f3024a13c2101ca170ca21c6c44b89d90b8a09048848391056204cc000882f106e19a433587d30e9a1cc423c83a107ea1e94350829e828b15c489085af13b21fe41cf80b70f9e1f6c0cc811f0a6a051450a41a987f22e741f8414587e63004278413387220ac40a240699a3235bc06f832706ca0d7c1d0815502b604cc0538069039a15cc0cf81a90b2216bc3fb8f530e4219a42918ba083531214570413386ca056c0aa832707420dac0df85ad090226d44c985910ca219bc0478d130ec20ab41c68985134200dc7bc40698b12169403480b105d5029e2d281a9026602c405380e700a2) (ReplayFast.packedGroup 6 0x4ae1e6832d070204ac02c81811a9226c2095cd4919dd03460f280d1037a2632068c38101a20e947f4812b0f6103460de899a81630ab416382c1066602c202cc2410ca60162058cb3307020f443d880d1016204ae329824104b103460db89f480b30164170825d093902c60db89e280d3162c02e4059a21e0b8c619825e80030b2c00082c7058201a40bd8d490969000616080010e760ab416384cd11ca3474058833314ba2c1454b8b1300b20e24884824107660fea058c8e5016229b45828387154a034424b8241023b09643d840b191ca02c41c6857b023a1c5c417883b0ea2125c52e8a971626104c56f411d871a15ec38b882f10763d4c3a88497152e2c4c5b98ca281630e342bd8717105e20ec7a98751092e2a5c58991271439016652e84df1609014e06d84668073355c0bb8de08003346400087351446000600080f9058e13344728039045a18f410b812a80730b1c47284cd000203e407e8039043e082c09983c30dae05041788535090500e616388e5099a000407c80fd00b204cc1e186d7007205041788539174a05f40bc80b100a634e201cc8e50071016626682c711ca000407c80fd04260d0402c88e50a6a0bc427b8f2d1ae210cc297906b1e1501662728058800304743288001099a08b431e8217045e04ae095813382f6355c0bb81711bc238bc828843b02c504ae1e186d7197a0692000c2c70001047651781b71609000600088e5055a0c1201cc12b023a0bc2000c16d11ca133400084c101fe348c2d3803902f6121433484b5066629745828133152d00e67788d5702ee05c42198de11c5e00e476d411d9aae05dc0b88de11c5e14d429c8202800305b447284cd000205040418215010a04740bd83c30dae103419082d71e9200720bdc4bf082a2b1208ec421023a10245d285031d21050621088e5025612d40be833309ba35c2095cef11dd610d46ab411d9de23bac2178eda80030bc40458535099a23940b6814107ea1b5c00083c3060e1c6c37d85390906082c0ff810306460474818816105b6169c18184850bc212c4095817b0c1e349c403881f0d921a740be8d7a86471b5c1e1847106460d8416b8ba503323eec30481a482f735dc0bd8df882573bc46f08d571dca01a4307812a890708e4192832109fe0b5c22d83f780f205821fac2f1011614d44c081631c5e0f160be8d44828305b426683f5078a020c10a83f707861b5c241814087ef108447284e305560d7c5d281991f3a13dc77581731c910f161fa816d099a44f421088e509ca00b436a870907ee08e489b8c6520a213dc1e243f78ffa040a1fac8e5099a44f427682f082db1334109821f045605b41a0870511ca1c2c27782f10b4e13ec01682ab0daa1294250835f174a06641fb819f06ae15441fa44fb800a26040b18d451c9e10b421981771c8638e46e2849f09f614f2277c4210a6a01664c081631c3e384c6a28e4f00b217a428d416d8e0a0d0411588e5099a13bc17884e509ee35c4796842d086614bc78f8f0b0a461d0c724816d1bed13de17884dd098a06dc51744ef868213b629a84e289cb26040b18e491c9e10d46a244e39302058c72b44df952e090424c4069949a2b3c53e80691589137658284c515f9133616385c48997044c80544c782ba1f9c39144c381820d9225fc33106662aea25bc2b3052905762ca815c87bf0f7c0e544b5958a06dc502413b81c2168409d402984820ac401480c70ec21e34260912e895f0e3c895449d8562132a24ac4d102160dc40e543bd9ea61e443d283bd0e39041604584d7020908162d3846109a2081424a856b01ba045a20ac32f15bd04ee23084150ad6138c09d449b81be16a4268909f03ae199a202c4050929125e1e88fe907522aca249c599165504662d380e1023101762d080b903121184268805d0409046633e8118891f0cc4240435d898a0d72245c387065a096477c44818752341201bc0370201059e2408166890f15ec876448587863312240c6ef1b1d11fe1238f4888f7297404f89ba88f30e442bd808080e30d9406f80710d52417474d44118cae1044884446b974e4422233c41f205510463f7883687f7448c41743c98726165468943bb8cde02021b6c78f106e3dba1a1c1dd06862e0c1b68fc71d2d0e860b18e2886e3036c2404305a266363c18286d70b8a26041608e2486071b5c0d242438b32344a0e6c39d0eea04c40e6819e840f135430a41c59dbe36442398eee81470d2472f409387f20dc4181402f81460fec1a88017003e11941d08411073a1c2c1e485ab005e41ec5d88ea1002605941218207038a024c2a083bb101d119605181db06a1028e0518d1906a1028e1fd8351002e007c0b180a3038606e45168a0d13fe285c22f8375145637342e289dd0ca61cd472b445f829a052c50640a3802e028a1fdcd4907f5117623380e68823070c23243fb8742005c0e181b90112285a1dec6c106a50e861a880171a32028a1bfc37f134604b44e3437f824e04a45664351802e0d441bf81c3160d0dfe00b835103720c6451843518b22005c00f81c3037e06e41a88b03142e26d46a48adb08a211640a686c310862afc3a585bb1ee62c021adcf85015d0d4618c81b9002e164400f80a3145a0d44506845108b20534361884313fe1d2c2dd8f7314550d461cc807b13ba02bc4178f53013a11fc4f7401988a2)))) (q (q (q (ReplayFast.packedGroup 6 0x5c51a4475802e2bc2238c017161511be00b8aaa88cf005c5944465802e28e2231c01713a110ee00b8b0e8843005c4bd4415802e28ba208c0171421101600b8a0487fb005c50e43f5802e2c121f8c01715f90fb600b8a4c87d3005c56943df802e2b521bec01715890dee00b8ad686db005c52a4367802e278a1b0c01714d90d6e00b8a5c86a3005c539433f802e263219bc01713750cb600b89d28653005c4e1430d802e272a182c017134d0b6e00b89ce8593005c5524291802e266a140c017155d097600b8a968497005c5894217802e28f2102c0171649080e00b8ab283d3005c53a41c3802e2c520dfc017159106e600b8a9c831b005c5324015801600542934151858e080a0a0c743009a0a5a095c4c50caa1714785411786be3842075c06f083d03762c2877481a302ec12a405d82a21dbc3ce805c8193060c09540c39632427a051c017149a12cc539405d89ce00ee6388314805f15dc35987db10620df427a846f0501007e329832c802f070c0df80c3003e005c0f4831907e9005e18c803b005e06e4161801708ea01747cb8375001e25da02ec3b9067e1b7465583610f69005e0dc801712fa00ec02e80a301d6085c0a040a3858a017201dc1b900760344182403b86320e340dc801706a2081400b897d0b2215cc3a0884110621c5c16d864d01760b24051401f818616b45d483e9018616b45d4801f1342005c4de85910ae61d0442088310a3a26dc29c803b07e1030e061805501863e640178f4b0372276413189fb0336047c0bf8367017203240348a1a819300bc18682170192037417840c387da0ca40178f4b022e030c00b8a57037227641ad8740822f06e44f540c983722862061c017066d02b626880e10b42097423083df020d01760dc80ac801f03240c6837b06da003a00bc0c300ba024400b405d80ba045c14880d0822f070c02e8091037227ea061c05d049502762c581a1031202ec38585a709a2118404e83fd0185017668c805d0122298202ec1c3022e14bc02e43fb80d2066a02ec1170daa168c01782df00ba162c05c818904e6027489c8e15207237fa02ec117005e162c385805c822f346401780b900ca00bc048819b023e06e450d830d1431027689c811701390fd60df81b912d90fb67c7802e87c719a46db437380d605820a2c3611f1504b60a280af824e04b44db406580ca02ba182c5ad17520c144b6432983ca00ba0a0c32905e1034e4188769072640140ca864d0132397a032c5a7017613442c38d6701a610fc32c836d00ca427c33b81d102820dcc2f64067858e019a1ebc38721dd06ee26881ba879b0e9425b40198b2a00621ddc4d51f6d034e2c380d287030e6488f425d81b6097215ec5930925039615e80e48427084c53e41b5815211fa0c7c5f1031d02be2d384610b0e134406981b5015d00a6337802886db13440da432d8ca229620f4c1e9005d007e16f8f99003d07a616f801f060a16b47cc81e8842f163c10b432381c20402182c2df057e007a180c3011811092e7cc80d081a70634270809c8157092c06984630156025a180c00705f908de382823685c71bfc18042e1989a0c020f0c1e116ed072e084848d0201007e00f821301a2005c0dc81cb03b606fc4be857316e62104418834305b5072e00b81db1f1e0d4200bc1c3037216b40f48017142d06d62c3846101b603540e584050039027638585a70979007e00f81b501a206e404e420b969a07741fc4133818e282a057c1330975027604e8017145902767c781bf12f1007e0dc81b50426034400f857307de3e3c5c3809d108220c4057834301d5070604c84108377162c13980b907d906d6017820b01a207040dd8263036a26e20e0ca1b04c607044bc42db815e25a2105c0d10415097e32983910775082e105801e80b719bc02d425d8b421344896422d86d6087e05d8f78842f15cc05784c91eb5084e10980d10372279a02ec05d0341084e10980d108ca098c1024213805e0344105c5ad03d108160dc81bf12d507a61318ba881a3070c06881e9063229da0f4c205063207a2102c31904c606fc4c941e9802e2a42068cd19063203440e18ac7013a21044188351015e291c7a581bf1341010611a80410d4d034668c81c3037e0c642b9835104c626f42c8809d1082211c41887d5015e261405d85af098213244d980df0b52126c06e81e901a2199a064c0c90a5a009a101c0850215069605d80df09a20b1c083417b83c62f820b6c6d10d6d050e114830082570e241d880588163050c152400185960b1c09580df01622b140958a5d00020e341568ea1162607947cc8d4913762a5c56f81f11edd04ae163812a8283359c1f183d682570b040588a5d0ca628740c18ac5055a2a5c12083b1032e21040959127162504ae00080b1055a287454b83b114ba2b140c184d102da031c1c6817b0e1604ac0a089ba832f0e3466d412b8482194c1c6857f1ede04ac41787930f4a169c82382cf0cd2121456f416d800202c4562838d14ba2a5c0bd8a1d055a060c1d880590ca6040c0b6822b0e763154589417b8ca6026405c910b06da26ea0b6c70b00022ea40a0c1890b1608140cd413388c2161c7df90391f9d04ae1c68831032d034680086a3020502c605880d1000207940de89a681a312d4058c2c701623e640588001055a0344196813303ca04aa099cd4914a9) (ReplayFast.packedGroup 6 0xd9c1c8805509ba0ac40448f8f0122104420a82170af600da0e4c1db09ba0b2c1dc81c883b70d9c0448411056216ec23f83910aee00dc0ed82168537286c0d889b8825704ac178427980062ea211bc1b709b907c623d83f482470e1c1c8835a81630f1c09180b083cf0e740c482d11b621b8c20c840d0c56192422380bf05f9079622c849683870ca422f8aea82e305c469c41b589f204fa0d5c73918d1069619e83b905860f541b1844e82b73b1c3418ec8824f06440ca812702ab10140d88304825b160c23082b8815f04b405789a0823b07847ab40e79dae3b842138d5281530cc419984b6814f0df42388375092d026e04d825d0766092a04dc3a9074a080a04bc37509790146109846e806f194c0f8871680070c6401b805106b6000c04b833704c6029c6a48d1907ea10ec24b846b0495025e0288319006e0d6c1c88f9904ba06347b7882f1a3235241258413092d01460de803706323e640c68d4900a20e1c04b8463097a3464247832c812f000c13185bb012e15dc2bd8482812f000c01b83191f32063404b83a51a92026c3298051070e1c5c0a3882f09c63d4c5b98d190925026e1c3815d06da098c27783610662121a04bc003006e3e6426f81bd0522098c164857b028e352425f405180a2000c05381bd1ade12f40a385770136003c16d4051800600dc05381bd02b9000e0018d1900a1024e1d28241023a0492028c00106323e6401b818d0e76079424d8ed10ca6070c0ae400380020c647cc8037031a13bc2e280030e763b42001c3191f3200dc0c684ef0b8a00040288dd7000600fc6a5817d1da21c147594051800205e411b8eb2806f3e6418c81a51a3206ac01b8051078a025a028c037034a06ac04d8319058e3e641e283f506fa0cdc14d838d024e20e43a7819506ca026406f81b5082d00de04981b501be0b1c193836506d605540ad805103ce00da049c3191f32069468c81ab012e024c05480b306ca056427281b9037a0e8c1f8409784ba0fd4125843b07920cda049c1a506ca0b1c04b81dd073609f40498278812f0e6c08980970016061a04bc2c701ce025c080806b003906ae0d580b7058e037c0da8365082f04040428050835716fc2a780b720ae0b1c6a480df03550fc604d838721da19440de830c878b06f41c3809b05220c3418282b3074a194419990ec87470cc425e430b9dda0c2c77b868d1de50c2e776830b0d0e3bc2185c6831dd9099613281ba84cf099c136c975037a285a113c50309950836113820d04da0c2a029c82100a61aa21a5c1730789099e0db82668653117c0a48a2c85df2c0456d8b07098e2c0a133c1b11369091e4e689c9138e131c4d64227841a089c21884231ad1089e6af842b1e01088e2a98e6e812f091c054809708d2105a0c6c18d06b60acc26f41c3837a0d6a0dcc2b3037a0a420c6c2b1056a0972095cd19044606e40e1812b008a19bc1d282b3070e06341e887af1ea61c845b9853f21da194c2998a62831b088c0dc8387038604ac0228d4906620ccc55b8a510ca614dc57185770e2e063441780a71ea62dcc57242238372352409590e5031a04ac87281b9038601146a482b3044626ac1c384810a662702111c1bd0371070e09581b9038643940de89c48387070c4e28a671a922ba40dc857f028d070e0e1812b008a299c1208d4915d206e41d282b304c62b2c329848a8387299c6a48ae903722c5c0dfc57b028d06e66a4812b06322bfc022866f0a662b6457d84c715f1063619881bd135504ae0958f990371051e329839107460ad40a3412b9a9212741d5812b06520c641f882b3044606341208653091606fc13182670385088e095832906320fc41c382b31a9212741d585bf1e9615b40e18651028f0cc4876412b863206f41f84045863200663cd80190a66346429b8aad15262aa40228d49150d01161d4833108a221243a881bd0446265c8728a40803312ec00c8d190a661e6c11381bd13324394521804504461ec40f2883104d62a8a022c33106662a240228a7a8033346425d832706be1e6c6a4850d06ca059427582f500322a3453f8331037a26742c280e3221a06740e6853b0e061c1420480c100f2140454f401989760d940a3850d1a92059426a84db09d61e6c00c81bd1322038c872853b150a10241a582ef07e604aa25dcd491a321e6c5408a990a66305454a42ef95362a0c1778a8e869728fc521814d147e290c52082ef8d860bba19fc73922190576290898f067e12ec4b4834b10861d2c2998537131626240ae8d4913050d2e290898f097625a419f8f9912fe2dcc299898a85df1654177834a8a4312ec68c896889770cfc0db8a29130909ee13d83e883af1184267859b04ea075c25d40878b86021a28fcdf91c9e05bc778451b8ca6261a28cc6510ca62772109c4bf06ea084a01cc03902fa05e469c4517859e049c65a45158262385a288c5c51d8102fe0f180be87ff0ffc200868b0d263ce2284c42105361052283c0170a0b0e1c8764017802e2cca000c017000111ee00b847a89ff005c4c044fb802e346a27bc0171a1113d600b8ce289df005c47244ed802e2f72273c0171095139600b883289c7005c57944df802e291226ec01713e9132600b8b26897f005c54544bd802e26c225bc017157512d600b8aec893b005c5734497802e2b7a249c01715e9120e00b8b1e88ff)) (q (ReplayFast.packedGroup 6 0x271c2bb8d49006e26b2014c2cb0052020c066826c81070b2c51889cd03662c1a014c02914620b2c0db8b06805300042c282cb058e033450b89dd005216542998a2c80530e0c33783b30e4200a442480830ea20734092833313fd033616582c7019a06dc52c40cd855a030e120866f224a210441887e903060ecc1c8825f032e0f6c401873d0e26024e2bb80330d3e063a02cc05901260a341448e208127368c1458da680b3386c71382931b49014e66990d4809b11fc0c2819f13be0ad40298a3707520134500838908fe194c02c89f101260f4428287af0a7e15ec2cd84d501c23d4c0618a2a812701341998a0080b3194c15a83a90482024c12c8059108215243a0405388fe014c09b89f080a711fc29d80250e66033433481f50da6135402940cd8382286423f87330b3a14ec1418a2b065203320e0c47f0e66288a0cfc47f21ca25dc0de8184809b11fc026818594522862036c2830b89013602689f108fe06f44bb8585040e0732026c04d13be11fc0de89770b0a098c1ce819f038228aa026c47f21ca06f44bb400586524402000c26f0aee00140c283830796000402682d104f613ac16382ad09de01b40018835106e1f743c7833b0582141c0db8ba902f2105426e839d07b6074c17e86ab0d761ae427983030a8a344c10b4185800a0b1c09ac0030145001616382ab058e09ec277826f0aee0e4438b88370f1e17140028001009a0b4415681350596097413c83bf073a30ac19d8185060104d6163827b09de09bc2bb83910e2e20dc3c7910b026a0b2c0f841358006000416382dd026a0ff216ec001073a0b1c13d84ef04de15dc1c88717106e1e3c1ed81d3106a1f74026825f05960b441258339004a0bf417b82fa809b0b2c02682dd00060ff216ec04d05ba000c198841085bb0b1c13d804d055a09bc2bb80030a32139c282404d855a0b1c000826f04f60b2c16e82f3036e0132174c6291e8501362e284ef04820ec40c183f50aee097c1c887170932092c4178835106e074c3d287dd0f1e0b342578337073a0ba4195804d05fa009417bc11f0d56450421d42e9892e05240d1802505d10bce16e82cb04de0b0412e84bf0aee051a174c1631c5e1c1472b42dd85960b1c0db835a814b1e3c05242af90821f9439083e30a250aae165835a84f70b2c13c8263000109be165800104de16ec13c426f800611c40db847e84cb0e4c1c8815c84a7000c1a8847f08ce0e44121825f09063e3c020422785ee093a027c3c1009e07342a781ad1eb2054c077845c842b101c0ad412b887204aa105c4330255079e218812a83c710bc09541e1885a04aa0edc42b02550746214812a8393109c0954151884a04aa0a7c423025504e621a812a826b0c640e44015873e005208ec38b0a2d043609c8264816702cc0a840198032000a022c045000503561d983bc80b30e4402c40c982d605e471640bf85620ad454a40258a66009204ec1bd084100968998024808315dc2bf82da804b01040018017004a027420284dd06660acc259852f08fd02760db80418082000c01283ef07fa0df429784710d66147441a88370fba1f4c0d88337013a0fd4328835d0a6a04aa020c04107de000c1fe818d04ba0d6c329818307620904012837d032e1e4c06480bf0a5e029a05fc3ef004a0df436a83c308320d0433483530a5e20f4238404180060104051c1b706cd010606a8025055e010418380a90145010601280d5055e010425b8333014501060018017004a035412082af00021b541e18419068202fc32980410f1620bc1ed8fe705d206dc20240418cd20e1c3c88353079a1e940f68c790eb6010206ac003046d02fe00182370147000c00b83ef02460f443d88831004a028c1f6852f04f5028e01281db0a5e028a012c347004901b613584ef05ba120a012c6d500da0c3c2d1873106be00941b482fe80db009418d404d86b6048c8848241105e126459d87a4804b14d48998024805b41141064025805a00942688703009a14bc0128533000600b409583ef0e862ea405f818d0b8a13bc75b8ec70866352c07d80f500d902fe1f7853300062ea41ce804d016e0bcc105404d8a5e00942998003005a0fbc02684d1099a03dc07e8ba900db1b5429786cf026204d441485530df601b433b867103a202fc304406d8b461cc489a836b066901362688742804b14cc001802d0d9e168c1f7870b055614bc06a87290cee19c40e88447004a078c026806d0e8609bc08687bf0ffa199a086c461047203cc0f08fca80db078c001860900da047411c80f3021a10740a783e1099a07862c58ba8821b199c266406d842a1efc106404d8daa110c82f81e7042a148c113820c804b1b5415580d50cee19c422386cf03a200b4394852f017e0434304804d0e8610f43de8be100da009482f410d8e52114c3de905f03ce07847aa40d58daa14cc01686cf0b460fbc398836906be1bec74b8c490006078c086847d01aa094c5d442ab8e0600b636786d5005a0aac1b4835f03a239dc370415b87fe10040ad84010d0e1a34766433d810a020c00e416180d62e3c7c0816081cf039c0954329898a04aa151c4e105461562178cd4909860eea0c3c00b001a061c0b042c382c613fc712425b84ae096c74740e781ce25cc6a7842b1da907961be843b03ca092a106c45b041a04aa15cc3f30255076e329809280ab) (ReplayFast.packedGroup 6 0x1342bb82f5028e281c15489f881c7000429d819b0172014c00081411f4503160008013018a024e29b804c808301b400982cb058e000402089d912e216141318f650722285c07e8193143e165468980e280830b7c0368013058e00041a380f305a20aa41c380f702ba25f432983a90b2a0b044b582410e821e3442087e9106201041ed871701263f9a07bc013058e000415682630b7603741ce8f650a32013408f809909b615dc6758835106e1f743c784f309e21aac17e81d304c2277429d82b881e714340098163068e0b1c00082ad01e6161413185bb1eca14642e2804d01fa03e42bb8193074e0d2c28240f3870e14340b1896f066205342478e310e6625f2036c1bd00260b2c16389d900da287c2ca8f6f105e3d4c3a080e3858227aa036c2cb0026143400087330552014c0b181cf009a04a4036853b00260134000859d05960b1c4ec86530506171450b8743057238e2036c0010e6616741658013058e2764329806d1b89031600982cb058e276461f89fa80a714dc00040458b06014c0fe8045052d021e32980c2808b021c005841f03e500c6018814f03b63592018cd6d03ce3c1a014c013058e05dc28c81b303e9004e68c80010a760b1c000832706de04b40b885c506be0da46a480df06ca004c2cf853300e216e43818705005212e4185807906620ccc7e1819d05fe06f44cf4029800205c42cf853300e216e437d87050e060c9c1b7812d0a6e0d940c38409058e17146a480df00263e640c5866920e239b42b584ad041a03e41108031018206f41758e97048e07d41948f33083607c2009c00109aa0004299800101be038c1b28d491a320c9c1b7812d018a004c081822b00520112062c001064e0dbc0968d4901be0d9404585310206004e163818700260312071cd1901ee000418480450a6614ec38280e300530b1c00085c502ee00a41948eeb02e605f40bc8e491ae237dc079811302c105c626a800081930b2c16380010b8a07540b880f301f2414c74f826702e203fc115808b065203246fb41d5858e00040bb81b7037a146482981d501de0d7c0cc81f582ba195428d417785960b1c00f417182e205dc0b58d4482e305c46e241f19b2e3c2c15c825083df01340d881b7136d065e83582e7021504be0e48d58823b13bc2e2818d1da101762e284ef1da100ee0018421007606dc19b403b859600ea020c83119ae1cf201dc09100ba0cac196803b05220c64210912710823d4c418811d060a3d441b4812f0c1a0d0c35e8040823b047419784bc80bb07d4196811d097a00ec148805d069a0b3c18283451ea2449c121836b1ea60c3410f812e80bb0174182832d0b32068c08e84bd00760a44103838d0e82060c1d588411086211c39e879f0ee20c5414781a680bb01741b481a3065a047425e803b05220eac1a283dd224e210c7a9879f025e081c18a81ed03ba183437c8234825f0d7c1b4815d04ca065a02ec05d1ea20c1202ec32d00760a4408e84bd05be0e3404b81ef04860c3201dc11d097a0ee4165812f03e220bc41d876f0f3a0afc18282cf1f3213dc21083ad0f5608fc02e832d065e081c01d81a680bb04bc08e84bd057e0c141678f9909ee07c441d8421075a1eac11f882f05960ee439a802507ba118c195805c825f0e34132812f060907c608e84bd044e0574757812f0e6a0c1404b832d18be07c418642278ca61f0438b830d00820b2c761811d097a07bc18241f586321082093cee91dae0544770411d823a0694148411d800204740fa815d0632049a0fac397000232aa093c2410562194c21083b1024d065e329878b105e0f6c5b18712824f13dc0cb8841224e07d208ecd3b0609034e0a88eba806f13fc01b8025042d00de0c88037032209e40008411075e0e4c2bf818101a610140aa82cf082a1424417883510721e943cc874f047e047409381d30132027c857824e81a7064413c8f510d7a0d141dc8e9709ba074c0ee8226806f000c10381b102d609e404b83950006013420883930afe13fc0008025068a085c88f84dd006e093c069822d108210542848741106a15143ee8535057213c201bc2b1006d08b6000822d1ea1081e25e8149084107e6169807682ab025c0aa81ef84f207bc0d881f103eb024419641f188b2003c23141ef84f2000c048821708b2003c232409782aa025c16d81b1000601320aac00302a9025e04b81b100060dd420841158baa04545a941d79d723af40e48d4c839b35d40e48f22838313642c185370309067e29d8026825b166c0c58f9901be04b46e54047848a0efc7b58046825b133c230909f025a075c301907103dd063e12082b10575061689c843f1fda042a09bc35f214902a60548497065e0df206ac9b7057226d2066cd63029e35aa041cf0d1e4207246b9402d847608f42af802c809f06dc20a401980520b2c00c82c1036e27ba014c2cb0052020c583804f037a2732027c2cb160e0b1c53780010a6e14cc5908b230aee0bd40a38ad1009e2bba041c3b30cde020c06a80cc81ef00042c2859f01fa03dc17540d580020b1c15683870b8a07e434a86970a6e14cc29d826903c6074409c8f131ac20d5478140cd800219bc01482cb0a6e14cc6a482ee810700a416582c7055a020c52c89b5071e0604120866f0afe3dbc01b882f15b60d041e080d48107000401482c7055a0e1429b81bd02ba))) (q (q (ReplayFast.packedGroup 6 0x34c053808d000606dc1b381bf082903762e284ef1df5029e04681230006000424b824b07fa0fd41ad81490af6195c2e2811d014e02047688e5701c20d1c334868917520a9c79e839d042207e2046c08d07ea0004053834703ba0e6c06e8393007602dc07281f708a60fe206ec00307fa092c121825d01ca2ea2053c0a70a5e0792046c003009e023406ac00305662ea40db8dcd0822013426e837501ca0774202408d8006023419880d3836e1042046c08d019f15ec1eb408d80060232024c5f900870004021804881970ccc0018404817f3f845e69030806300c406a40a182fa34f2024c0490215027e1b3809f0829018e12480630819023627a84fb07f9022e773812f1dbd022616482b908dd01f623882f506f901861e781d6806b06dc026846505ea1012019c407017d0076269808b094a03d40198035003a36f40a88dba803b0004252808900c203ec00e8225011a3664792807d1d3902360a88e6b1b2a0c74747408981a63b1a00ec4a500c201ac07d80891b323c94778808d0c3a05e44158df9034600fc81e85330039022603584a501f6054477281791be63ca401f85b70039018675681511d510076000806101ba0ddc88f801d04f2044c0cc406180c2063413c81f71b9a0e7c24440618006000472f80611fc202247ce40618076093c0d882b109b900d607d80f500023adc6dc8d931e063a9c788808d0c222de2019c08b094a03ec07a8001041e03bc01a8eb71b72364c7818e8900c20234859825700661dcc3bb87630ebe02840d880ca806b0004107862b0432129407d80f502a236ec75d8d951d1e096c7728035011a42cc1e787770ef20adc3af87a3050a02840bc8be1032237cc0428307019e198a077c4d501dd022e25280f3011603e407b8e4f02e6086477840f782a203da07cce39043205cc76d40f79c8605cc10c8ee481e703ec07a808b01e6000407b81511b763aec6ca8ea902d2390a07bc0011d8e36646de8f2522523ab4046861d105503ce0008eb71b72364c7818e39038e3a9a077c0f3000603ba079cf3d1aee05f43828ef081df3a740008ec701ea03ec6cc827d04ae0d9c12781b722520d6c0358fe1073232ac7ce40e381c603bc792814f1e5903be0f181511e3d038e7888f0303a23c2a06fcf1b1e5607246c040dd86c60d7c15284ab026d03560e68f0e817f0d7c78b406d9d2e110200cc33f0031016e1c68242808b0e441214019808a031c3c18019162201b450d85990b0a16fc52d80e1017e016c54a404580321e0c588800109aa042402286690cde12e454a844b053901163c1801900da286c0228b030b0a16fc52d865508f22c42036c5850002037c0d782f10339011605c80010381006626a85370002006405c81c0803314ec2c285bf000209a400c8045221a16142df8a6b056a00042e282e51d6e3b040f187031d8d011619482b90b8a0b94785401994e22c7415a865506521442009c2b91e1d000600085370032011416580dd161203540008013162201b41548ac306ea2b72009c019008a0b2c06e8b090aee0b1c52d80131436097c1608a9481bb03540098001036e013429d857701ba01140098019058e278400082a9028e283a06ec2c7008a006400989e107060ab416c8a3b01ba0ccc50182c104c627cc0028a2c81bb0b1c0228019002627841c182ad07a21ec441884b32212280c1318a2c81ab004c00c80450596032614d81b7037a25e2062c32904cd021e69b81d11a65014e043805303ce078c6aa40879dae354c1058ee880a7353c09c8ed8808b14cc00040419c8e079c71b4029887e04ea00cc019008a014c01480010a7614dc1638041008a171404380190296165c2868013059606dc06280dd1eca112409880fd01de03241948b01160e296426d8577076a0e445a182ae81933c2c6b88e4903920fdc78f40c5859600640db81b1008a000429d8537010e052c2cb8013058e0ab413381ef137a09943e0800509b60ed4418899309aa03841574029800214ec29b82c7008201142e2801900260b2c07c80ff05ce3d9401481b70362099c06a83291e1500a6022802880a706dc0bb404580a6010428680c5008a000413184d90b060b1c00891070a763e8c38187050df61c7c07c80e304190316000804104c6143406280c9002214ec38286fb208a038e170905c81931434022c00109b2160c163844501de038402240c58002010413180870032004c16582c7036e06c40f78265137a0574329857706260202049c70705c5021e000859d0e660a0c020806d0a1a004c00082a902c6014c00c814b05960b1c2e2808702ee14ec0d880c901aa1d0c71c4087836e0062036c0010b0a3d9407e81928083010416582c1055a006416381b70a1a01b40d8815d1326021c4de406d802600042ce87330552014c1418163027e0322020c2c1003206dc286806d008209cc0bb406d8002161416385c509b202e4022c1930a7614dc022404180a6000400c82c70296143429d804109aa443413987050e0609a401c820d06ae157c20f82390b860d3a020c001002603e407f822f1d3e17347248e4f03c6050471c4019808201b400982c7000200640ae896d0ca6188404940198082004c16382ad018a0e1c071851901e61c6c1d48595003215ec689850506660b044f340f38082031400982c701e6275c17a8053009903ce009800100a6) (ReplayFast.packedGroup 6 0x12e429c84768037005c05c8029001e00ec05a801d205a12442688045015603840018f87003617f4151850b0b9a036401c401d802e11842688045001a000c0008273049a056c01d867b003a00a45f28403004205b401cc1b102aa1042014c04504f2069404b401d808a09cc0008e8704f1006e07080f6802f01540228001002e0ee47a88045003a015400b8a2301c2006c1a48045223e005a00dc045077206942e2800d000600041b1839907a6042401e80971716006c33c815f0a3e14bc0018001058613fc3498e48803b015400b8045034a1714000800901c2134c013802900be0e0402e809706c63a8c25084a9003a03ec27c8038803b12a425084d3004e0004004804501c200341bb8101067a007427084fd0ad5017e02a8349002d017688f80448053015400b82bf0089005e2e28017001a000c00083fd07ea1cec12581230af63b440148f3c80ab059c022c063002e0004022818d04ba194c004805500be017413c405f802e000c1fe80250b4e09041d881830ca6048c00085c507ea0b0c3e083c30dae121441786690f221e9414a82cd03da333a02ec5a7002e009421d870b0b1602e4139846100ca15ac188807d0a2a13a202ac18d00021cec02e404580c6000c0008045007606c426e8f6f031e20bc04c809f0f22024410b813300bd011603180011f1e0e6427785c51956011402a864b040501561649109105e1dbc00184dd097e05242bd8391001a0004040846b034e19a414080c7053e14bc044805108923adc3448f10808b00047c785c509de018c1588ed10e6a015402280c30409011602a80011f1e13bc2e2806305623b4439a83991956019c022849280ab000c02a406780023e3c27785c500c60ac41cc8cab001a000c05281491c4a4144036834500ce170c0bd406d8562090405f80991005019e0008f8f09de1714768873500060e6465582c30b76094c2078eb70a6a0ae2031c00309be093c0018367002e0d6c1cc800119560db40a48f8f06c215ec2778063012207a41219127071a210442383ed10621dc41a28711034e1aac063831f06e20bb2031c4d30982005c1ad8f8f06c215ec2e284ef0732000c1b3800119560db40a4809103d2166412180f1224e0e34420884707da0d2441887710b76112438881a706a21aac14482b9063e3a9c03b8e3880bb09e4031811c802f000c036801700ce04d41c181bd00ba00ec0db841109ba0cc41208fe900e61ec202ec3cb00ba09e40128135000601b400b80670002194c0db84dd048201cc3d88125011a05e4221835904c607fc2e2903d1bad01ce3298383000620c412c87c101de1012036c05d0fe6019c0368003026a01740008653058604642e2406da2660172033c2b50269017600180a307961cec000805d07961cec13c80638172162c000800d1d9609cc26891391d8a40e43438ed280531a24040400d8052003410d80d0805300a400380630152000c01284ff02c6037a031c0670052018c003800d0422086c0018279073a098c0fc84ef0b8a00a4001802509fe033a033c02900c6001c006821d0c7a189400090fd0f7e3e7c03981010176080432e85a703b1018e0068211043600041ee86f900d900a600681fb01fa00a40c6800d043a0004381827901160472014c00d0422019c07e82788047000401190fd000d0036014800d000608a4031889f1752019e000839f016e3d2c1db4063801a08a4014863d0462018c068800680c7018c03382c504f100a63818a23001a08c40588a25001a02c438180850c7e000407f81570dba00a40748b748053000408e802904f103fe0588703001a000c00085cd06e60b5c07f835f077e047470a827881ff003411880b10de60c82058c703001a18e4118863d0006000407e8007004a029c27f8163031a38c41e380b1117a02a207ec7031445037e38387031c61033e3818e568117000405c819b0216040425384d72106075a03fc2b3019d0036383800c80c30d24003400d80c203440008233001a17d431c807f04ee0c8a03fc0010e3e30bc188864701620c5c003406181a20004119800d00fe18fc0308277024203e42e24061886e1cec000810b0202129c37480df0116018412e866f049501fe06880010466003407f827721ea077c085810100fe129c2fa863f01fa19742ea830301521c0c04540ff800200342e281cb0c7e00941388255091a3f0406ec703006103460009098801b0004119800101ba034400640fd9e9609e2006c0012132037400680f984c609e2006c0dd0bf600040f5800d0929037638180f909de03740be8d7e81f317ec00090990c7209e4000839f016e16fc0858101022e09fc2a784ab0492018c01080070d9a1cc207bc001021103d60d883fc81e7373406940ef84c6013a06cc00108aa036463640d380fa10ea046c003019604941b3406980024252027c003009d00a600781ba800f1cec001808d00522ea405d84d104e60684069806906f2001c03340d38006000427f8163014e393434586931cb2394421b80e504523c72014c02906b6092c04680010ca6002413c827301a6334c12e818d1929034e07084d10002162c05c8105087e009c086813b03c900a6046800301a600a4051c2b5014500a62688001191e323405382790b1600a2069c08d0002063464780a707f609e2053c003000213fc1d04029817200a2046c003014e)) (q (ReplayFast.packedGroup 6 0x20d4135402b8056143c76a816f1bc900ae76e816f1bd9003626d8635064a051400684f10fbe1f2c10e80e700f605d4287812a801b047c006402780261c0c02d801b0016003c00a80130dfe1c0c01580270dfe002c01b801b003a047c0b780af0286039a013c039031605cc013805d035a039c02a81b504523a5a015c015001600dc00d801d0056052c0e7804d12e2285c02784db025206042be82b9143e13c42ca87d90fc20e4c3d3876d02e606542368ed6805700dc01e80c8800b0014022806b1c65004e0058015001e006c03c8173000a00dc009800901c600661b2801900960312009c03b041a017401a8061005603b41b2806900da099a007c015001e00f400985cd007200fa009c00f0016006c00e801300f21c0c11480490126011c02a81c506fd01566ee8dd9029e376a009c00b003600f40bc80650e06004a024c70300ba017a007c01b0016003a021c0771a7d00a60438e41027238fa005c0150002006c00e8197004a016402190f1010a0124005815b207600a402a407d800208d2005c03d003a006c2af83d9208a002c41682388017006c00e9045007a0f642af800b0bf208e201bc0371c3901460288e44808b078c0a78e40802f005c2f5804480d701ac00240779a8607446a0406780fa019c6f881db1be9019e03e8077027237ba032c07f00c901060338041041604e471a408783b607847234079824e01e40a781e31dc500b600a80010059021600a8043215901e676c81d11da9017e07680608053036c0144045805e01e4022805e81071c0c003405f8076127c02f408188ae0b9a010c06f004101fe03f81d103c6379203fcdf1029e37a203ec0871a6901ee04180cd03ce076c782407783c2074469a4075868e04fa039c34102c9017e00b856a80a338f40a78e4c8027014402f801300e300e403880348027016c0088267000200440cb805b03de0ca4009405f80020c6402f8162807f1734060803f0782054c06b406580ca37d2036c00508e638cc035c1d11c6d01a66c28d89029e361a033cd411a7a078c6a1406383de031413382b91bce05ac71a40458236129c251883e801300540008407001200f420f806f00ea0422004c5c50166018c381820d0dde0114382801d000200f42e2804b080e00dc7a3865d00ce002470c8dcb06be0dac07683e68013180402280330e0a0074000802700d6002421e406784ce03240f780c505723c3477f8ed70a1e05e471a8f551bcd00262e3864d000200247cc810f0412114c7368f59012a0562032cdef02a2379a031c0431f89007e000844d04e2042200cc519036e007a001c01900050186801800280bf06ac001405d8446000a02dd10d000501660c9800280af0c24001405584ea000a028c13d0005013e154800280230044001404ba1ca000a023ce9f000501162d88002807b14cc001403b8b36000a01cc59f000500de39c8002806b16e400140338b6a000a017c5b3000500ae2c28002804b160c0014023804201bc01140218006009c0108fa3004603b4012402980061364013859b0b06000407080ad05a9009682e84448047000c2c1913901da09d2010c00309b2160c000859b004209d4076802b05320612010c0030b3601bc1ec80570531007629b8002803714ec0014017833e000a00ac4d50005003e06e820c801b439c00140079042000a002ce351c7e054472340038006001c65880168007003400380050006137400b81b1058a00ec6e68050800b005c003800d000a3e3c00782c5012d003e007801c800b001c00d8017000a008401d807b1b9a00541c680230486124c1ba8466804712d41ba8482802b001c00b8021007602dc7f0801b00f6000c00680151f3a16fc2a7801d017a001400084b706f60524893884714461dc41f28705034e1efc72f80c708160162010c1b1000b006c00184ed002e001c1cb801d001a000410b8405082a0e343e08d13105e1e74010803b1956104401b8097059e0cbc047852d062a0a1c0024021801a001c0018405003a005c03d852f08220dd402640078036003400b800304f23d2c003809b004206dc0278237019601fa010c007002e09e47a5801b001a000c1fe824b06fa0fd402d825c800f005c13c839f016e06642df85550312373400d800701ca012c023401d803a06dc00e800d002e06c401d8189073e02dc6e6817f0332034c08f807b004a00840118213077204541504025801a0f7c27183750991008e00d801d057a060c006802109b6008c8938c15108212dc01784b48047006c00682f506f5008600d800d08ce0fa422c8474803b006c00680170006085c232840505ea11640268411003a0b141fe401d8006005c6e6809c8037003400b80030036044413c80251b9a00d4069401b802e0004660801721fa009400b801b01aa007400680f3002d0076001803b037203d200dc00d0152000c0b184ff0002029c3828e22801b0d1c006801703ba008405b8278801b0d140008d3b1ea2007400d8017001a07740198be08043007400b839b000206a200ec017000202ec7bc836b1ea203e200dc2bf0046005e00180170c9a13bc1398653049d005e02a8045002e006c01080b9003a0182010c4d100d2011200dc01709a201140708001020e005c02a8001008a02e400d801d1d0e001a00ec1a504f1006e00b80b909a20004004804501c200a400d82a71eba) (q (ReplayFast.packedGroup 4 0x1c14383801b007a083400081090022036c2588215083d0036001803d00e5002e001803d20cd00260148042800f009400a80030e0a001a001c00300121c0c0084009803600f400680030016006c01e80228007002c00d803d003a000c2af80130012005c0178033001e00647dc80eb0e12173c2e186bf003e05cc0b58eef1bbe078c6ec401f85f201f200cc17300a5005e00a8083003600f400e802d003600f40018083000201bc82e821501d5004e00d8003002e427401e82e91f62000410a400d803a00b2004c009001a003e00d803d000600bc00f400d80121c0c01d801500690026005801b001200540204009802a006c001803d00de417400680370036002472681e31ca1002600d8009001e391c72586811c91003e0f180191c9d003600d803d0006002c715800d1c6e0284037905d1c7600543438e34801b00f422680a08007002c00d800f002a004c3818051002600540078037007a009c001800d01921c0c379800b0036052c0a681bd005625ba006c00f06c9000e00987030de60054007800b003600f400e80570006052c026800d0572070c015c325043a00c2006c0130e06005402b801d007a000c0a5804d004e1bcc007800b003600ac0e18577001900ae00586f3007a000c015811f0e06015c00e814b009a136c2ba84f10fba) (ReplayFast.packedGroup 2 0x1002a000c383801b007a0074002800707d610243a1800d00ce05ac00440058002000c382801d00220202000c00300360054382803d00e2004c005800f000200540018707003600f400e8075000a0084031401380061c1402d400f8692000a002c00502d60192000c0150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30838 : (runProg 6 (evenMask 217) (s30838,get4 s30838 0) p30838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h62 h64 h72 h80 h84 h103 h108 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z971 84),Z5240,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1751,Z6254,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z7287,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4171,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1146,Z5521,Z1146,Z1146⟩,⟨Z1949,Z6480,Z1949,Z1949⟩,⟨(R u56 Z2841 56),Z7517,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4451,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1357,Z5718,Z1357,Z1357⟩,⟨(R u108 Z2176 108),Z6658,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7735,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5089,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z6060,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z6880 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3852,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1027 84),Z5268,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1818,Z6353,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7328,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4215,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1193,Z5552,Z1193,Z1193⟩,⟨(R u103 Z2006 103),Z6516,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2908 49),Z7557,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z460 12),Z4528,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1408,Z5801,Z1408,Z1408⟩,⟨(R u108 Z2223 108),Z6692,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7774,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7054,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5424,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6404,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z7364,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4322,Z292,Z292⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5601,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨Z2999,Z7662,Z2999,Z2999⟩⟩,⟨⟨(R Z509 u76 76),Z4587,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5980,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2299 45),Z6771,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R Z7845 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z793 16),Z5151,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1591 93),Z6154,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z7166 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1118,Z5464,Z1118,Z1118⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6444,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2783 u120 120),Z7493,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4384,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1309,Z5662,Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z6592,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,Z7697,Z3043,Z3043⟩⟩,⟨⟨(R Z560 u76 76),Z4692,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),Z6012,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6843,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3378⟩,⟨⟨(R u84 Z923 84),Z5216,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6202,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z7243,Z2522,Z2522⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,Z5247,Z988,Z988⟩,⟨Z1760,Z6262,Z1760,Z1760⟩,⟨Z2574,Z7309,Z2574,Z2574⟩⟩,⟨⟨(R u84 Z183 84),Z4194,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1154,Z5526,Z1154,Z1154⟩,⟨Z1962,Z6486,Z1962,Z1962⟩,⟨(R u56 Z2847 56),Z7526,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4476,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1362,Z5732,Z1362,Z1362⟩,⟨Z2182,Z6666,Z2182,Z2182⟩,⟨(R u124 Z3100 124),Z7742,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5095,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z6068,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6924,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),Z5276,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1824,Z6362,Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z7342 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4220,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1198,Z5566,Z1198,Z1198⟩,⟨(R u103 Z2011 103),Z6528,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2942,Z7600,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z472 12),Z4534,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1412,Z5846,Z1412,Z1412⟩,⟨Z2235,(R Z6700 u64 64),Z2235,Z2235⟩,⟨Z3246,(R Z7790 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z771 u80 80),Z5127,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),Z6124,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7082,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1852 108),Z6414,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2720 113),Z7372,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4332,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u72 Z1241 72),Z5612,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 Z2047 56),Z6564,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3021 u60 60),Z7674,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4599,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5988,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2305 45),Z6809,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5159,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z6168 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z7203,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5474,Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z6454,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z7502,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z345 103),Z4403,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,Z5671,Z1322,Z1322⟩,⟨Z2133,(R Z6600 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3080 124),Z7706,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z564,Z5058,Z564,Z564⟩,⟨(R u93 Z1489 93),Z6020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3452⟩,⟨⟨Z927,Z5223,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6214,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z7251,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),Z5253,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z7314,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4202,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,Z5533,Z1165,Z1165⟩,⟨Z1970,Z6494,Z1970,Z1970⟩,⟨(R u56 Z2856 56),Z7540,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z429,Z4495,Z429,Z429⟩,⟨Z1375,Z5742,Z1375,Z1375⟩,⟨(R Z2210 u44 44),Z6676,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7754,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6080,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2385 45),(R Z6991 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z5284,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1831,Z6380,Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R Z7352 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4234,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u56 Z1205 56),Z5576,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2022 103),Z6534,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2964 62),(R Z7626 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z491,Z4550,Z491,Z491⟩,⟨(R u12 Z1419 12),Z5960,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2273 108),(R Z6712 u64 64),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3263,Z7808,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5133,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u29 Z1567 29),Z6134,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2467 108),Z7086,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z4123,Z87,Z87⟩,⟨Z1095,Z5444,Z1095,Z1095⟩,⟨Z1856,Z6426,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7387 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u72 Z328 72),Z4342,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1281 93),Z5624,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6572,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u124 Z3029 124),(R Z7681 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z531,Z4619,Z531,Z531⟩,⟨(R u29 Z1471 29),Z5993,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z6830,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5178,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z6184,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z7209,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,Z5488,Z1136,Z1136⟩,⟨Z1936,Z6462,Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z7507,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z383 72),Z4427,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1330,Z5688,Z1330,Z1330⟩,⟨(R Z2158 u44 44),Z6612,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3085 124),Z7718,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5062,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1493 93),(R Z6028 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6858,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465⟩,⟨⟨Z954,Z5228,Z954,Z954⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z7259,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),Z5261,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1796 103),Z6284,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R Z7319 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4210,Z247,Z247⟩,⟨Z1180,Z5541,Z1180,Z1180⟩,⟨Z1974,Z6504,Z1974,Z1974⟩,⟨(R (R u56 Z2865 56) u64 64),Z7544,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4519,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5769,Z1394,Z1394⟩,⟨(R u108 Z2217 108),Z6682,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7762 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z718 u80 80),Z5109,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z6092,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z7022,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),Z5298,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1842 u44 44),Z6392,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7357,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4251,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u84 Z1228 84),Z5592,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2026 103),Z6546,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z2976 124),(R Z7651 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,Z4556,Z504,Z504⟩,⟨(R u84 Z1441 84),Z5968,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6759,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3309 124),Z7833,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5142,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1581 93),Z6146,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z7132,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,Z5455,Z1108,Z1108⟩,⟨(R u108 Z1862 108),Z6434,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2770,(R Z7394 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z332 72),Z4352,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1293 93),Z5653,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2071 72),Z6584,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3033 124),Z7691,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z555,Z4671,Z555,Z555⟩,⟨(R u29 Z1477 29),Z6000,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6838 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨(R Z907 u20 20),Z5211,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1655 u80 80),Z6194,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z7238,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,Z5512,Z1142,Z1142⟩,⟨Z1945,Z6473,Z1945,Z1945⟩,⟨Z2831,Z7512,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z391 72),Z4442,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1353,Z5710,Z1353,Z1353⟩,⟨(R u108 Z2166 108),Z6624,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3089 124),Z7725,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5067,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1497 93),Z6046,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6874,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3493⟩,⟨⟨(R Z960 u20 20),Z5235,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,Z6244,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z7278,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z972 84),Z5241,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1755,Z6256,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7289 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4172,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1147,Z5522,Z1147,Z1147⟩,⟨Z1950,Z6481,Z1950,Z1950⟩,⟨(R u56 Z2843 56),Z7518,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4452,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1358,Z5719,Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z6660,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7736,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5090,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z6062,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6903,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1028 84),Z5270,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1819,Z6354,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z7332,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4216,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1195,Z5553,Z1195,Z1195⟩,⟨(R u103 Z2008 103),Z6518,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4530,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1409,Z5806,Z1409,Z1409⟩,⟨(R u108 Z2224 108),Z6694,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3237 u61 61),(R Z7775 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z724,Z5118,Z724,Z724⟩,⟨(R u29 Z1554 29),Z6118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z7055,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),Z5425,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1849 108),Z6408,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),Z7365,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z4326,Z293,Z293⟩,⟨(R u72 Z1235 72),Z5602,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2041,Z6556,Z2041,Z2041⟩,⟨Z3018,Z7663,Z3018,Z3018⟩⟩,⟨⟨Z510,Z4588,Z510,Z510⟩,⟨(R u84 Z1450 84),Z5982,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2301 45),Z6773,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3320,Z7846,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5152,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1592 93),Z6156,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z7180,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,Z5467,Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z6448 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7495,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4387,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1311,Z5665,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6594,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,Z7699,Z3044,Z3044⟩⟩,⟨⟨(R Z561 u76 76),Z4706,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),Z6014,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6846,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩,⟨⟨(R u84 Z924 84),Z5217,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6204,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z7244,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1016 84),Z5248,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1761,Z6264,Z1761,Z1761⟩,⟨Z2575,Z7310,Z2575,Z2575⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4195,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1155,Z5527,Z1155,Z1155⟩,⟨Z1963,Z6488,Z1963,Z1963⟩,⟨(R u56 Z2850 56),Z7531,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4487,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1368,Z5733,Z1368,Z1368⟩,⟨Z2187,Z6668,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7743,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5096,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z6070,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6948,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1032 84),Z5278,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1825,Z6366,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z7343,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4227,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1199,Z5567,Z1199,Z1199⟩,⟨(R u103 Z2013 103),(R Z6530 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2946,Z7607,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z473 12),Z4535,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1413,Z5856,Z1413,Z1413⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,⟨Z3258,(R Z7793 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z772 u80 80),Z5128,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z6128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z7083,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5436,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1853 108),Z6416,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2731,Z7373,Z2731,Z2731⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4334,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5616,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6566 u64 64),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z3023 u60 60),(R Z7677 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4602,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z5989,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6824,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5160,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6172,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z7204,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,Z5475,Z1133,Z1133⟩,⟨Z1924,Z6456,Z1924,Z1924⟩,⟨(R u56 Z2791 56),Z7503,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u103 Z346 103),Z4404,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1323,Z5674,Z1323,Z1323⟩,⟨Z2136,Z6606,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7707,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5059,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1490 93),Z6022,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6854,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩,⟨⟨Z934,Z5224,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6216,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z7252,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),Z5257,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1786 u39 39),Z6276,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z7315,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4203,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5535,Z1167,Z1167⟩,⟨Z1971,Z6496,Z1971,Z1971⟩,⟨(R u56 Z2859 56),Z7541,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5746,Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z6678,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7759,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z5104,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6082,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2386 45),Z6996,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1036 84),Z5292,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,Z6382,Z1834,Z1834⟩,⟨Z2626,Z7353,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z285 72),Z4235,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u56 Z1210 56),Z5580,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2023 103),Z6536,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 Z2965 62),Z7638,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z492,Z4551,Z492,Z492⟩,⟨(R u12 Z1425 12),Z5962,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6755,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3296 124),Z7809,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u16 Z780 16),Z5138,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1568 29),Z6136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2472 108),Z7087,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,⟨Z1098,Z5448,Z1098,Z1098⟩,⟨Z1857,Z6428,Z1857,Z1857⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7388,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u72 Z329 72),Z4346,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1286 93),Z5633,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6578,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u124 Z3030 124),(R Z7684 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z550,Z4651,Z550,Z550⟩,⟨(R u29 Z1473 29),Z5994,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6831,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨Z1645,Z6186,Z1645,Z1645⟩,⟨(R u113 Z2514 113),Z7211,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,Z5489,Z1137,Z1137⟩,⟨Z1937,Z6464,Z1937,Z1937⟩,⟨Z2828,Z7508,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z385 72),Z4430,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨(R Z2159 u44 44),Z6614,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7719,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5063,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1494 93),Z6030,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6861,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3488⟩,⟨⟨(R Z957 u20 20),Z5229,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z6228,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z7260,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),Z5262,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1808 103),Z6288,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),Z7320,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,Z4211,Z256,Z256⟩,⟨Z1181,Z5545,Z1181,Z1181⟩,⟨Z1975,Z6510,Z1975,Z1975⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7545 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5782,Z1396,Z1396⟩,⟨(R u108 Z2219 108),Z6684,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3211,(R Z7765 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z719 u80 80),Z5110,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6100 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7029,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1040 84),Z5302,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1845,(R Z6400 u64 64),Z1845,Z1845⟩,⟨(R u124 Z2668 124),Z7358,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4314,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1229,Z5593,Z1229,Z1229⟩,⟨(R u103 Z2027 103),Z6548,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z2987 124),Z7655,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4567,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u124 Z1443 124),Z5974,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6766,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7835,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),Z5143,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1582 93),Z6148,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z7140,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z5458,Z1111,Z1111⟩,⟨Z1867,Z6436,Z1867,Z1867⟩,⟨Z2779,Z7489,Z2779,Z2779⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4367,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1299 93),Z5654,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6586,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),Z7692,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z556,Z4675,Z556,Z556⟩,⟨(R u29 Z1478 29),Z6006,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2319 109),Z6839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩,⟨⟨Z908,Z5212,Z908,Z908⟩,⟨(R Z1656 u80 80),Z6196,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2518 113),Z7239,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z5515,Z1143,Z1143⟩,⟨Z1946,Z6474,Z1946,Z1946⟩,⟨(R u103 Z2832 103),Z7513,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z392 72),Z4444,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1354,Z5711,Z1354,Z1354⟩,⟨Z2171,(R Z6628 u64 64),Z2171,Z2171⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7726 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u12 Z579 12),Z5068,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z6050,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6875,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3495⟩,⟨⟨(R u84 Z967 84),Z5236,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1736,Z6246,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z7283,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z5242,Z979,Z979⟩,⟨Z1756,Z6258,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7307,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4186,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1148,Z5523,Z1148,Z1148⟩,⟨Z1951,Z6482,Z1951,Z1951⟩,⟨(R u56 Z2844 56),Z7523,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z402 72),Z4470,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1359,Z5720,Z1359,Z1359⟩,⟨(R u108 Z2178 108),Z6662,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7739,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5091,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z6065,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6922,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),Z5271,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1821,Z6356,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7338,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4218,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1196,Z5554,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6520,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2933 113),(R Z7560 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,Z4531,Z466,Z466⟩,⟨Z1410,Z5810,Z1410,Z1410⟩,⟨(R u108 Z2225 108),Z6696,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3242,Z7782,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z729 16),Z5120,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),Z6120,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z7056,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5426,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6410,Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z7369 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,Z4327,Z298,Z298⟩,⟨(R u84 Z1238 84),Z5603,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2042 56),Z6558,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3019,(R Z7666 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R Z511 u76 76),Z4594,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u124 Z1452 124),Z5984,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2302 45),Z6774,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,(R Z7848 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z830,Z5156,Z830,Z830⟩,⟨(R u93 Z1593 93),Z6160,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z7183,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1121,Z5468,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6450,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2785 u126 126),Z7497,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4388,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1316,Z5666,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6596,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3051,Z7700,Z3051,Z3051⟩⟩,⟨⟨(R Z562 u76 76),Z4707,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),Z6016,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R Z6847 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3385⟩,⟨⟨(R u84 Z925 84),Z5221,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z7248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z5249,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1762,Z6270,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z7311,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,Z5531,Z1158,Z1158⟩,⟨Z1966,(R Z6490 u64 64),Z1966,Z1966⟩,⟨(R u56 Z2852 56),Z7533,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z406,Z4492,Z406,Z406⟩,⟨Z1369,Z5737,Z1369,Z1369⟩,⟨Z2189,(R Z6672 u64 64),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7746,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5097,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6072,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1033 84),Z5279,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1828,Z6368,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7345,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z4228,Z281,Z281⟩,⟨Z1201,Z5571,Z1201,Z1201⟩,⟨(R u103 Z2015 103),(R Z6532 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2952 62),Z7618,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u12 Z475 12),Z4536,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1414,Z5954,Z1414,Z1414⟩,⟨(R u108 Z2270 108),(R Z6706 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3260,Z7803,Z3260,Z3260⟩⟩,⟨⟨(R Z773 u80 80),Z5129,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z6130,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5438,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6418,Z1854,Z1854⟩,⟨Z2734,(R Z7376 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4335,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1254,Z5618,Z1254,Z1254⟩,⟨(R u103 Z2057 103),(R Z6568 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3026 124),Z7678,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4603,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),Z5990,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6828 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5164,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1612 16),Z6178,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2511 113),Z7206,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨Z1928,Z6458,Z1928,Z1928⟩,⟨(R u56 Z2794 56),Z7504,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4422,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1327,Z5675,Z1327,Z1327⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨(R u124 Z3083 124),Z7708,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u12 Z567 12),Z5060,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z6024,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z6855 u64 64),Z2329,Z2329⟩,Z3458⟩,⟨⟨Z936,Z5225,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6218,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z7255,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1021 84),Z5258,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1788 u39 39),Z6278,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z7316,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4207,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,Z5536,Z1170,Z1170⟩,⟨Z1972,Z6498,Z1972,Z1972⟩,⟨(R (R u56 Z2862 56) u64 64),Z7542,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4516,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5756,Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z6680,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7760,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z696,Z5106,Z696,Z696⟩,⟨(R u93 Z1527 93),Z6086,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z7004,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1037 84),Z5293,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,⟨Z2628,Z7354,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z286 72),Z4236,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u56 Z1216 56),Z5587,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2024 103),Z6538,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2970 u60 60),(R Z7642 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,Z4552,Z502,Z502⟩,⟨(R (R Z1435 u20 20) u60 60),Z5964,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6756,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3297 124),Z7810,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 Z781 16),Z5139,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1569 29),Z6138,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2473 108),Z7089,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,Z5449,Z1101,Z1101⟩,⟨(R u108 Z1858 108),Z6430,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2750 56),Z7390,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4350,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1287 93),Z5638,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6580,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u124 Z3031 124),Z7688,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z551,Z4655,Z551,Z551⟩,⟨(R u29 Z1474 29),Z5996,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6833,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨Z900,Z5208,Z900,Z900⟩,⟨(R Z1653 u80 80),Z6188,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2515 113),(R Z7214 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z5502,Z1139,Z1139⟩,⟨Z1940,Z6470,Z1940,Z1940⟩,⟨(R u103 Z2829 103),Z7510,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z386 72),Z4432,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1347,Z5701,Z1347,Z1347⟩,⟨Z2161,Z6616,Z2161,Z2161⟩,⟨(R u124 Z3087 124),(R Z7722 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u12 Z573 12),Z5064,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),Z6034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z6862 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨(R Z958 u20 20),Z5230,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1729,(R Z6230 u64 64),Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z7266,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1025 84),Z5263,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1809 103),(R Z6292 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),Z7323,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z265,Z4212,Z265,Z265⟩,⟨Z1183,Z5546,Z1183,Z1183⟩,⟨Z1976,Z6512,Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z7552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4526,Z455,Z455⟩,⟨Z1406,Z5796,Z1406,Z1406⟩,⟨(R u108 Z2220 108),(R Z6685 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7770,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z5114,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z6106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R Z7030 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1041 84),Z5306,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u108 Z1846 108),Z6401,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7361 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z290,Z4316,Z290,Z290⟩,⟨(R u72 Z1230 72),Z5598,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2028 103),Z6550,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2988 124),(R Z7659 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4568,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u84 Z1444 84),Z5976,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6769,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3317,(R Z7836 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5147,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1583 93),Z6150,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2493 49),Z7158,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z6440,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7490,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z334 72),Z4378,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1304,Z5657,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6588,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3035 124),Z7695,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),Z6008,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨(R u84 Z920 84),Z5213,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1657 u80 80),Z6198,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2519 113),Z7240,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,⟨Z1144,Z5516,Z1144,Z1144⟩,⟨Z1947,Z6476,Z1947,Z1947⟩,⟨(R u103 Z2833 103),Z7514,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z395 72),Z4447,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1355,Z5712,Z1355,Z1355⟩,⟨(R u108 Z2173 108),Z6654,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3091 124),(R Z7729 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5072,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1499 93),Z6054,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6876,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩,⟨⟨(R u84 Z968 84),Z5237,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1749,Z6248,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z7284,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z980,Z5246,Z980,Z980⟩,⟨Z1759,Z6260,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z7308,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4187,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1149,Z5525,Z1149,Z1149⟩,⟨Z1961,Z6484,Z1961,Z1961⟩,⟨(R u56 Z2846 56),Z7525,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4471,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1360,Z5724,Z1360,Z1360⟩,⟨Z2180,Z6664,Z2180,Z2180⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7740 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5093,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6066,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2360 109),Z6923,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨(R u84 Z1030 84),Z5272,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1822,Z6360,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z7339,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4219,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1197,Z5558,Z1197,Z1197⟩,⟨(R u103 Z2010 103),Z6524,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2934 113),Z7592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4532,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1411,Z5838,Z1411,Z1411⟩,⟨Z2230,(R Z6698 u64 64),Z2230,Z2230⟩,⟨Z3245,Z7789,Z3245,Z3245⟩⟩,⟨⟨Z750,Z5122,Z750,Z750⟩,⟨(R u29 Z1556 29),Z6122,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7064,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5432,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z6412,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z7371,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4328,Z300,Z300⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5607,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u56 Z2044 56),Z6560,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3020 u60 60),Z7673,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z512,Z4595,Z512,Z512⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5986,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2303 45),Z6798,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5158,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z6164,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z7202,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,Z5472,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6452,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7501,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z344 103),Z4402,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1321,Z5667,Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R Z6598 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3079 124),(R Z7704 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4708,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1488 93),Z6018,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6848,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3403⟩,⟨⟨Z926,Z5222,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6212,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z7249,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z5252,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1763,Z6272,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z7312,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4198,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z5532,Z1160,Z1160⟩,⟨Z1969,(R Z6492 u64 64),Z1969,Z1969⟩,⟨(R u56 Z2853 56),Z7534,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4494,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5738,Z1370,Z1370⟩,⟨Z2209,Z6674,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5101,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z6078,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6951,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1034 84),Z5280,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1830,Z6378,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z7348,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z4231,Z283,Z283⟩,⟨Z1203,Z5572,Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z6533,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2953 62),Z7625,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z478,Z4549,Z478,Z478⟩,⟨(R u12 Z1416 12),Z5958,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6708 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3261,Z7804,Z3261,Z3261⟩⟩,⟨⟨(R Z774 u80 80),Z5132,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z6132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7085,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5443,Z1091,Z1091⟩,⟨(R u108 Z1855 108),Z6420,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2743 62),Z7383,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4336,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),Z5620,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2058 103),Z6570,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z3028 124),Z7680,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z524,Z4604,Z524,Z524⟩,⟨(R u29 Z1470 29),Z5992,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6829,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5173,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),Z6180,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),Z7207,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1135,Z5480,Z1135,Z1135⟩,⟨Z1930,Z6460,Z1930,Z1930⟩,⟨(R u56 Z2796 56),Z7506,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z382 72),Z4426,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1328,Z5679,Z1328,Z1328⟩,⟨(R Z2157 u44 44),Z6610,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7711 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u12 Z568 12),Z5061,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),(R Z6026 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6857,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z953,Z5226,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z7257,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),Z5259,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z7318,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4209,Z244,Z244⟩,⟨Z1172,Z5537,Z1172,Z1172⟩,⟨Z1973,Z6500,Z1973,Z1973⟩,⟨(R (R u56 Z2864 56) u64 64),Z7543,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4518,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5760,Z1383,Z1383⟩,⟨(R Z2213 u44 44),Z6681,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7761,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z715,Z5108,Z715,Z715⟩,⟨(R u93 Z1528 93),Z6088,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z7011,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1038 84),Z5297,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1840 u44 44),Z6388,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7356,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z287 72),Z4250,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5588,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2025 103),Z6540,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2975 124),Z7647,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,Z4554,Z503,Z503⟩,⟨Z1440,Z5966,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6758,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3300,(R Z7811 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5141,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1580 93),Z6140,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2478 108),Z7091,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,Z5454,Z1107,Z1107⟩,⟨(R u108 Z1859 108),Z6432,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2754 62),(R Z7391 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z331 72),Z4351,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1292 93),Z5646,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2069 72),Z6582,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3032 124),Z7689,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z4656,Z554,Z554⟩,⟨(R u29 Z1475 29),Z5998,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6834,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨(R Z906 u20 20),Z5209,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1654,Z6192,Z1654,Z1654⟩,⟨(R u113 Z2516 113),Z7233,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z5510,Z1140,Z1140⟩,⟨Z1943,Z6472,Z1943,Z1943⟩,⟨(R u103 Z2830 103),(R Z7511 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z389 72),Z4434,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1348,Z5708,Z1348,Z1348⟩,⟨(R u108 Z2164 108),Z6620,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7723,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z5066,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1496 93),Z6038,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6869,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3491⟩,⟨⟨(R Z959 u20 20),Z5234,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1730,(R Z6232 u64 64),Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z7267,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3850,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1026 84),Z5267,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z7327,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z4214,Z267,Z267⟩,⟨Z1190,Z5550,Z1190,Z1190⟩,⟨(R u103 Z2004 103),Z6514,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2902 49),Z7553,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,Z4527,Z459,Z459⟩,⟨Z1407,Z5797,Z1407,Z1407⟩,⟨(R u108 Z2222 108),(R Z6688 u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7771,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z5115,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z6108,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z7039,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5419,Z1042,Z1042⟩,⟨Z1847,Z6402,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7362,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z291,Z4318,Z291,Z291⟩,⟨(R u84 Z1232 84),Z5599,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2029 103),Z6552,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2997 u126 126),Z7661,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z508 u76 76),Z4572,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u124 Z1446 124),Z5978,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2297 45),Z6770,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7844,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5148,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1590 93),Z6152,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z7165,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1117,Z5463,Z1117,Z1117⟩,⟨(R u45 Z1880 45),Z6442,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7492,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4380,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6590,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3038,(R Z7696 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z559 u76 76),Z4691,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),Z6010,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R u84 Z921 84),Z5215,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1658 u80 80),Z6200,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2521 113),Z7242,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4170,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1145,Z5520,Z1145,Z1145⟩,⟨Z1948,Z6478,Z1948,Z1948⟩,⟨(R Z2835 u120 120),Z7516,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z398 72),Z4450,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1356,Z5716,Z1356,Z1356⟩,⟨(R u108 Z2175 108),Z6656,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7733,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z618,Z5088,Z618,Z618⟩,⟨Z1500,Z6056,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6877 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3498⟩,⟨⟨(R u84 Z970 84),Z5238,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z7285,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30838 ok30838)
