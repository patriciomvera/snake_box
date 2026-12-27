import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139651399532616) (lf 90117) (lf 90117)) (node (lf 9002857884217955877012) (lf 16846225512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 65426915254295) (lf 139104933028069)) (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (node (lf 4362575925) (lf 134151425392676) (lf 4362575925) (lf 4362575925)) (lf 8389369885) (lf 1121531563521802424)) (node (node (lf 10478164998020038606860) (lf 16845438984) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12027736550504451858438) (lf 7047274567) (lf 3522875)) (node (node (lf 11068532865973856010252) (lf 1130511269750145062) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 44535388872717) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 2483134469) (lf 109961632350236) (lf 2483134469) (lf 2483134469)) (node (lf 105015642742935) (lf 7674593206973476683784) (lf 105015642742935) (lf 105015642742935)) (lf 9076798002144061571270) (lf 69826975162455)) (node (node (lf 1215997189164187654) (lf 139651399532616) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980091061) (lf 118759604551736) (lf 16980091061) (lf 16980091061)) (lf 15101321375) (lf 1139548160517701820)) (node (node (lf 12886196380) (lf 1044920335231418382) (lf 12886196380) (lf 12886196380)) (lf 57729796874311) (lf 16577781927) (lf 3342663)) (node (node (lf 11745452175) (lf 972878680487821339) (lf 11745452175) (lf 11745452175)) (lf 8707854107422429315212) (lf 140203907735787) (lf 1835104))) (node (node (node (lf 1543577607) (lf 138549069316126) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023605) (lf 108860778528776) (lf 66524816023605) (lf 66524816023605)) (lf 123159866687688) (lf 140204310323383)) (node (node (lf 7748434236364146507923) (lf 7379481342685233922078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 114362497499206) (lf 12953575599) (lf 12953575599)) (lf 15101305049) (lf 3482023)) (node (node (lf 3691372583) (lf 1044920335634071572) (lf 3691372583) (lf 3691372583)) (lf 110514274869385) (lf 1080992019110461640) (lf 3490145)) (node (node (lf 16107552940) (lf 1071964473856475204) (lf 16107552940) (lf 16107552940)) (lf 1071978770662473870) (lf 62129856913489) (lf 136350046027806))) (node (node (node (lf 13355901063) (lf 117659421818926) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558540946620442) (lf 101164599672846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1826971) (lf 66528306077785)) (node (node (lf 100615985488007) (lf 747682759421771784) (lf 100615985488007) (lf 100615985488007)) (lf 1581247) (lf 7852630117) (lf 3522845)) (node (node (lf 7046750217) (lf 1130537656955863062) (lf 7046750217) (lf 7046750217)) (lf 128107668906121) (lf 68726792429645) (lf 3375473)) (node (node (lf 64324987297813) (lf 1044953871208480856) (lf 64324987297813) (lf 64324987297813)) (lf 712787) (lf 16577896691) (lf 109963242962996)))) (node (node (node (node (lf 1106053) (lf 136355548954736) (lf 1106053) (lf 1106053)) (node (lf 65424767508519) (lf 16846258284) (lf 65424767508519) (lf 65424767508519)) (lf 119311441748167) (lf 1135043461982863588)) (node (node (lf 95118293049483) (lf 139650191573046) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094074925) (lf 8560226090190170095654) (lf 4094074925) (lf 4094074925)) (lf 16980353229) (lf 1040507)) (node (node (lf 1302559) (lf 1130494775330652172) (lf 1302559) (lf 1302559)) (lf 127008023060679) (lf 7449927719) (lf 3440961)) (node (node (lf 11611185293) (lf 1130522264866586662) (lf 11611185293) (lf 11611185293)) (lf 100344827939109294114947140) (lf 9298240007368016167116) (lf 3506559))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925142) (lf 7674674271766769500168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798002144061472918) (lf 136905775538391)) (node (node (lf 11745222795) (lf 138552156323916) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 7674737355146901635140) (lf 1564735) (lf 1564735)) (lf 2089183) (lf 14093884496544365527102)) (node (node (lf 15033958556) (lf 1130534357884059662) (lf 15033958556) (lf 15033958556)) (lf 48933703852101) (lf 66528037642313) (lf 3244369)) (node (node (lf 16040452263) (lf 1130531062167699512) (lf 16040452263) (lf 16040452263)) (lf 16040730823) (lf 17114734831) (lf 2080894))) (node (node (node (lf 4764852231) (lf 105564659515436) (lf 4764852231) (lf 4764852231)) (node (lf 136901614297269) (lf 8560262102494514708488) (lf 136901614297269) (lf 136901614297269)) (lf 778333) (lf 9372063017957968363702)) (node (node (lf 99516339626131) (lf 8855401020266358947884) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292319) (lf 118761215164496) (lf 12819292319) (lf 12819292319)) (lf 1594336947366314084) (lf 3178761)) (node (node (lf 127005338427527) (lf 1130534358286712852) (lf 127005338427527) (lf 127005338427527)) (lf 128107668906183) (lf 7449976939) (lf 3195235)) (node (node (lf 1466419) (lf 16845930564) (lf 1466419) (lf 1466419)) (lf 62128917192781) (lf 1657386792527921232) (lf 109962706092076))) (node (node (node (lf 9195012228) (lf 139649654702126) (lf 9195012228) (lf 9195012228)) (node (lf 1548443) (lf 118757188632596) (lf 1548443) (lf 1548443)) (lf 2056395) (lf 13872496543863466164312)) (node (node (lf 963857191810515078) (lf 882790748243132424) (lf 963857191810515078) (lf 963857191810515078)) (lf 11953940561512800755716) (lf 16443580645) (lf 3227941)) (node (node (lf 7046897673) (lf 828752501791981604) (lf 7046897673) (lf 7046897673)) (lf 8560262138234951729288) (lf 139104396091627) (lf 3277175)) (node (node (lf 134702322573477) (lf 1130534362850115672) (lf 134702322573477) (lf 134702322573477)) (lf 133055269986450) (lf 16577880243) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855654) (lf 16846274670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 122610110881943) (lf 1135041812513980596)) (node (node (lf 112711552835717) (lf 131954281152576) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107757) (lf 7674728341350577111096) (lf 8389107757) (lf 8389107757)) (lf 8523620447) (lf 2056427)) (node (node (lf 10671546511) (lf 1044920335097200652) (lf 10671546511) (lf 10671546511)) (lf 127008023044231) (lf 16040927463) (lf 3178821)) (node (node (lf 130303739076749) (lf 1130537658029604902) (lf 130303739076749) (lf 130303739076749)) (lf 130306155323589) (lf 9298226494919463764140) (lf 1409068))) (node (node (node (lf 11074117765) (lf 95668115193886) (lf 11074117765) (lf 11074117765)) (node (lf 1515577) (lf 7305793433487435923464) (lf 1515577) (lf 1515577)) (lf 66526963769431) (lf 140204444672183)) (node (node (lf 11745353871) (lf 138552827412566) (lf 11745353871) (lf 11745353871)) (node (lf 8523358271) (lf 7969930296323065118788) (lf 8523358271) (lf 8523358271)) (lf 53332690018385) (lf 1148555359906676926)) (node (node (lf 125906229502117) (lf 738675560972320788) (lf 125906229502117) (lf 125906229502117)) (lf 48933166948361) (lf 136905372803303) (lf 3359063)) (node (node (lf 96218744414351) (lf 1130537659237564472) (lf 96218744414351) (lf 96218744414351)) (lf 13624729743) (lf 16040943791) (lf 131951865233436))) (node (node (node (lf 9597689991) (lf 136350985551916) (lf 9597689991) (lf 9597689991)) (node (lf 1116998273120780468) (lf 8781316788803793485836) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1827037) (lf 9372058511608756486326)) (node (node (lf 98966046916740) (lf 9150666034429723279432) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325151) (lf 130856380121176) (lf 17114325151) (lf 17114325151)) (lf 1925351) (lf 3244303)) (node (node (lf 126455515504774) (lf 747682760361295894) (lf 126455515504774) (lf 126455515504774)) (lf 128107132035269) (lf 16040943819) (lf 3178857)) (node (node (lf 12148170899) (lf 1071965573368102982) (lf 12148170899) (lf 12148170899)) (lf 15101206733) (lf 16175194345) (lf 100067235512366))) (node (node (node (lf 13422895238) (lf 112162266251316) (lf 13422895238) (lf 13422895238)) (node (lf 1564827) (lf 118757322850326) (lf 1564827) (lf 1564827)) (lf 6510321741) (lf 136905775456473)) (node (node (lf 237595) (lf 1130522262853320712) (lf 237595) (lf 237595)) (lf 112163609419908) (lf 15906676933) (lf 3391789)) (node (node (lf 15772000427) (lf 972867689868099620) (lf 15772000427) (lf 15772000427)) (lf 15772262603) (lf 139104127639725) (lf 3219847)) (node (node (lf 134702591025317) (lf 14496784472) (lf 134702591025317) (lf 134702591025317)) (lf 7852302357) (lf 8389566579) (lf 112163071557696)))) (node (node (node (node (lf 872488965) (lf 95667980976156) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 6125057697579801018376) (lf 101717107859607) (lf 101717107859607)) (lf 135804116164807) (lf 69827109511223)) (node (node (lf 918828892453707914) (lf 112163608428616) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953559197) (lf 108863999754296) (lf 12953559197) (lf 12953559197)) (lf 8523603999) (lf 139104664527037)) (node (node (lf 12953313437) (lf 16845471756) (lf 12953313437) (lf 12953313437)) (lf 48933166964805) (lf 16577847527) (lf 3211591)) (node (node (lf 61026049777679) (lf 1130511270958104632) (lf 61026049777679) (lf 61026049777679)) (lf 8707854109071898132676) (lf 69826438324271) (lf 1572928))) (node (node (node (lf 13221798021) (lf 112160789856286) (lf 13221798021) (lf 13221798021)) (node (lf 4362543159) (lf 107761266884616) (lf 4362543159) (lf 4362543159)) (lf 123709622509769) (lf 140204310421719)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (node (lf 4228243487) (lf 118760409858116) (lf 4228243487) (lf 4228243487)) (lf 1585320401457348688) (lf 3219847)) (node (node (lf 125356406571173) (lf 1130504671472320532) (lf 125356406571173) (lf 125356406571173)) (lf 57729796874249) (lf 132506789388489) (lf 3375457)) (node (node (lf 16174669997) (lf 1130522266879852612) (lf 16174669997) (lf 16174669997)) (lf 999913480043151502) (lf 9372026984762366017710) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 100067235512366) (lf 10134610055) (lf 10134610055)) (node (lf 516157) (lf 118756651761676) (lf 516157) (lf 516157)) (lf 1810587) (lf 66528440393785)) (node (node (lf 10256777044238822162438) (lf 1130481580922486792) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1441187619047702584) (lf 1876069) (lf 3391773)) (node (node (lf 2617548809) (lf 1130511268676403222) (lf 2617548809) (lf 2617548809)) (lf 128106595131529) (lf 68726792478797) (lf 3162479)) (node (node (lf 16308920467) (lf 16845946950) (lf 16308920467) (lf 16308920467)) (lf 16175079633) (lf 16175177937) (lf 138550143057966))) (node (node (node (lf 11476770955) (lf 138550545711156) (lf 11476770955) (lf 11476770955)) (node (lf 2056371) (lf 107763145932836) (lf 2056371) (lf 2056371)) (lf 1024093) (lf 136905641238713)) (node (node (lf 1269907) (lf 1130534357481406472) (lf 1269907) (lf 1269907)) (lf 1630279) (lf 15369543845) (lf 3391797)) (node (node (lf 1417261) (lf 16845668388) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 132507057823917) (lf 3441021)) (node (node (lf 6936804533563976614036) (lf 1071984265065775208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12544308438262308438036) (lf 8389566517) (lf 139650862661696))))) (node (node (node (node (node (lf 155653) (lf 131955086458956) (lf 155653) (lf 155653)) (node (lf 9002857885867424645268) (lf 1130534364192292972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 65426781003799) (lf 139104933028021)) (node (node (lf 42333143932933) (lf 131953610063926) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362575917) (lf 7674674288259443916838) (lf 4362575917) (lf 4362575917)) (lf 15101305037) (lf 1121531562716496056)) (node (node (lf 85837127663780156267462668) (lf 1130481581190922252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14430052551) (lf 7047274535) (lf 3350935)) (node (node (lf 11611234469) (lf 1130512369261789222) (lf 11611234469) (lf 11611234469)) (lf 59928820162573) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 4630618117) (lf 112160655638556) (lf 4630618117) (lf 4630618117)) (node (lf 135801968320663) (lf 8560036922513145774088) (lf 135801968320663) (lf 135801968320663)) (lf 8191327264458147414166) (lf 69826975031351)) (node (node (lf 9961448981879698046982) (lf 117661435084876) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12684992669) (lf 127555697705016) (lf 12684992669) (lf 12684992669)) (lf 1827031) (lf 9335178535360133824700)) (node (node (lf 15033680028) (lf 1130531059349127182) (lf 15033680028) (lf 15033680028)) (lf 44535120453641) (lf 15503777959) (lf 3457357)) (node (node (lf 16040452267) (lf 972878684984377400) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898083468) (lf 16175194347) (lf 1966192))) (node (node (node (lf 4764803079) (lf 95669054717996) (lf 4764803079) (lf 4764803079)) (node (lf 8120639541) (lf 7969930263337716285448) (lf 8120639541) (lf 8120639541)) (lf 136354476007638) (lf 140204310192311)) (node (node (lf 1220629) (lf 9372062969021915398174) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 118760544075846) (lf 12953575583) (lf 12953575583)) (lf 15101272273) (lf 3514795)) (node (node (lf 10847144912193109417990) (lf 1130531059751780372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 119311039013063) (lf 1117020816129425608) (lf 3514795)) (node (node (lf 131954281660588) (lf 1130534361507938372) (lf 131954281660588) (lf 131954281660588)) (lf 1712209) (lf 62129722695761) (lf 138549069316126))) (node (node (node (lf 13356032135) (lf 131953073193006) (lf 13356032135) (lf 13356032135)) (node (lf 1564861) (lf 118756785979406) (lf 1564861) (lf 1564861)) (lf 1728715) (lf 66528306077753)) (node (node (lf 118208171532423) (lf 1130494775062216712) (lf 118208171532423) (lf 118208171532423)) (lf 1581241) (lf 7315693637) (lf 3359007)) (node (node (lf 3825508361) (lf 10067337238) (lf 3825508361) (lf 3825508361)) (lf 8560262142083443769540) (lf 68726792429613) (lf 3457393)) (node (node (lf 93091568025198314593337380) (lf 1130531064315183192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16309215443) (lf 16443662547) (lf 136351522422836)))) (node (node (node (node (lf 1138821) (lf 138554572243056) (lf 1138821) (lf 1138821)) (node (lf 65424633258023) (lf 1130537662861443182) (lf 65424633258023) (lf 65424633258023)) (lf 135804250415315) (lf 9298276040563618513076)) (node (node (lf 112710479093899) (lf 109964048269376) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094074909) (lf 114360350015526) (lf 4094074909) (lf 4094074909)) (lf 14832738461) (lf 2072827)) (node (node (lf 10551960965571011592206) (lf 828747552983023628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 118210990497927) (lf 7986798663) (lf 3506497)) (node (node (lf 15906218149) (lf 1044926383417786406) (lf 15906218149) (lf 15906218149)) (lf 100344827885064449117683724) (lf 9298240007368016167084) (lf 3539327))) (node (node (node (lf 11074084997) (lf 136349911810076) (lf 11074084997) (lf 11074084997)) (node (lf 9076626847213796245654) (lf 8560117987306438590472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076798001593970114710) (lf 136905775538359)) (node (node (lf 96217938911367) (lf 139651667968076) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362592311) (lf 7969885260326791331908) (lf 4362592311) (lf 4362592311)) (lf 1826975) (lf 1148555360443678942)) (node (node (lf 3557138469) (lf 1130537656418992142) (lf 3557138469) (lf 3557138469)) (lf 57729796874309) (lf 8121098345) (lf 3391829)) (node (node (lf 12819226767) (lf 1130533261190987832) (lf 12819226767) (lf 12819226767)) (lf 14027382927) (lf 140203907735727) (lf 86871887822876))) (node (node (node (lf 2617434119) (lf 112161729380396) (lf 2617434119) (lf 2617434119)) (node (lf 136902151184567) (lf 118756383326216) (lf 136902151184567) (lf 136902151184567)) (lf 761931) (lf 9372063017957968232630)) (node (node (lf 99516339626117) (lf 7379562416274619760686) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325175) (lf 127557308317776) (lf 17114325175) (lf 17114325175)) (lf 1892581) (lf 3326217)) (node (node (lf 127005875298439) (lf 1130537656821645332) (lf 127005875298439) (lf 127005875298439)) (lf 119310502125705) (lf 16040960235) (lf 3228003)) (node (node (lf 3691421747) (lf 1044943975603830854) (lf 3691421747) (lf 3691421747)) (lf 62128917192777) (lf 132507192107241) (lf 131952938975276))) (node (node (node (lf 109960357789828) (lf 100067638165556) (lf 109960357789828) (lf 109960357789828)) (node (lf 2056381) (lf 134150351650836) (lf 2056381) (lf 2056381)) (lf 1663131) (lf 13872496543863466033208)) (node (node (lf 963870386419851410) (lf 1130511267736879112) (lf 963870386419851410) (lf 963870386419851410)) (lf 125907840344261) (lf 15638241477) (lf 3211559)) (node (node (lf 3154485291) (lf 882795697320525860) (lf 3154485291) (lf 3154485291)) (lf 8560262142083443769480) (lf 132507057873101) (lf 3424633)) (node (node (lf 134702322573461) (lf 1130537661385048152) (lf 134702322573461) (lf 134702322573461)) (lf 7852466245) (lf 16309182643) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 139654889193596) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 1130538762775740532) (lf 101717107957927) (lf 101717107957927)) (lf 135804250415303) (lf 1135043461982748852)) (node (node (lf 112711552966797) (lf 136352327729216) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 8560172056890246201400) (lf 8389107741) (lf 8389107741)) (lf 6510338079) (lf 2072701)) (node (node (lf 14966579351) (lf 1130531059214909452) (lf 14966579351) (lf 14966579351)) (lf 1035945575462789254) (lf 16577798375) (lf 3195205)) (node (node (lf 8707709974640019669132) (lf 11141341222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130306155323533) (lf 9298240007367613317292) (lf 1425454))) (node (node (node (lf 13221601413) (lf 98966650126366) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558581) (lf 7674728314962298044424) (lf 35737953558581) (lf 35737953558581)) (lf 6510288969) (lf 136905775440087)) (node (node (lf 783713206178758790) (lf 131956428636256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309039) (lf 8560226106682844512324) (lf 4228309039) (lf 4228309039)) (lf 12986944728738600517712) (lf 9408965512754617893054)) (node (node (lf 125905692565637) (lf 747682760227078164) (lf 125905692565637) (lf 125905692565637)) (lf 57729259970569) (lf 132506789404873) (lf 3277145)) (node (node (lf 131403384938639) (lf 1130538758749208632) (lf 131403384938639) (lf 131403384938639)) (lf 14966907023) (lf 17114718439) (lf 139648446742556))) (node (node (node (lf 10134560903) (lf 138550008840236) (lf 10134560903) (lf 10134560903)) (node (lf 136351858475188) (lf 8560027917512914272268) (lf 136351858475188) (lf 136351858475188)) (lf 1810643) (lf 2039929)) (node (node (lf 98966516703364) (lf 9372026963314640552008) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581121) (lf 134154915053656) (lf 1581121) (lf 1581121)) (lf 1990887) (lf 3195157)) (node (node (lf 126456052375686) (lf 1130494776001740822) (lf 126456052375686) (lf 126456052375686)) (lf 114912455598217) (lf 16040943787) (lf 3211625)) (node (node (lf 16308936883) (lf 1130534361642156102) (lf 16308936883) (lf 16308936883)) (lf 16174948557) (lf 16175194321) (lf 105564793733166))) (node (node (node (lf 13422895236) (lf 117659824472116) (lf 13422895236) (lf 13422895236)) (node (lf 2056383) (lf 6789149506826970382372) (lf 2056383) (lf 2056383)) (lf 8389402717) (lf 136905775456441)) (node (node (lf 253979) (lf 1044920334828765192) (lf 253979) (lf 253979)) (lf 1026932878649892996) (lf 15906676901) (lf 3457325)) (node (node (lf 11745452171) (lf 1044925283906158628) (lf 11745452171) (lf 11745452171)) (lf 13758980235) (lf 130307900154029) (lf 3375485)) (node (node (lf 134702591025301) (lf 14496522328) (lf 134702591025301) (lf 134702591025301)) (lf 12544308438262711205956) (lf 8389599349) (lf 131954281152576)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 6789140484234552836104) (lf 135802102669479) (lf 135802102669479)) (lf 118211661586583) (lf 66528440148023)) (node (node (lf 918828892453707908) (lf 131954818023496) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16980123837) (lf 8560226100085774745656) (lf 16980123837) (lf 16980123837)) (lf 15101321431) (lf 1139548161054703836)) (node (node (lf 15100797085) (lf 1130494775464869902) (lf 15100797085) (lf 15100797085)) (lf 57729259987013) (lf 16040911047) (lf 3227975)) (node (node (lf 11142112669538808283150) (lf 891813891691561016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 8117504253868195217548) (lf 69826438291503) (lf 1638472))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 66524816023607) (lf 7674737322161552801800) (lf 66524816023607) (lf 66524816023607)) (lf 136904298930391) (lf 140204310421687)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 127556503011396) (lf 8523341871) (lf 8523341871)) (lf 1585320401457315920) (lf 3227907)) (node (node (lf 125355869642884) (lf 1130511268542185492) (lf 125355869642884) (lf 125355869642884)) (lf 57730333745161) (lf 136904835899593) (lf 3408225)) (node (node (lf 16174817455) (lf 1044942876092203076) (lf 16174817455) (lf 16174817455)) (lf 1071971074081079438) (lf 1974385) (lf 109961766567966))) (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (node (lf 499755) (lf 127552744914956) (lf 499755) (lf 499755)) (lf 1827027) (lf 66528440295513)) (node (node (lf 100615985488019) (lf 1130484879457419272) (lf 100615985488019) (lf 100615985488019)) (lf 175926223028284) (lf 7315726437) (lf 3440925)) (node (node (lf 7046750245) (lf 1130522263792844822) (lf 7046750245) (lf 7046750245)) (lf 128107668971721) (lf 68727060930637) (lf 3211631)) (node (node (lf 1089971177462849682) (lf 1130531063778312272) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 123709085556937) (lf 16175145169) (lf 139649654702126))) (node (node (node (lf 11476787339) (lf 139650057355316) (lf 11476787339) (lf 11476787339)) (node (lf 2056363) (lf 114360215797796) (lf 2056363) (lf 2056363)) (lf 761885) (lf 136905641107641)) (node (node (lf 1269899) (lf 1130537656016338952) (lf 1269899) (lf 1269899)) (lf 1468229559387750471) (lf 9003074085041038983332) (lf 3359031)) (node (node (lf 11068532865973856059428) (lf 828753601303609382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 59928551710789) (lf 139104396091597) (lf 3473789)) (node (node (lf 9002857885867424759972) (lf 1130534363923857512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1761367) (lf 139104933028083) (lf 112163608428616))))) (node (node (node (node (node (lf 155659) (lf 138552156323916) (lf 155659) (lf 155659)) (node (lf 1499191) (lf 1130537662727225452) (lf 1499191) (lf 1499191)) (lf 65426780905495) (lf 136905641205941)) (node (node (lf 42334217805837) (lf 136351656640566) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575901) (lf 101166210285606) (lf 4362575901) (lf 4362575901)) (lf 16980386013) (lf 1121530463204868280)) (node (node (lf 10537312397) (lf 1130484879725854732) (lf 10537312397) (lf 10537312397)) (lf 15503794375) (lf 7986864231) (lf 3375425)) (node (node (lf 11611234445) (lf 1130517866820010022) (lf 11611234445) (lf 11611234445)) (lf 59929625468997) (lf 130307497500845) (lf 3408255))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 91268592222216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798002144061571222) (lf 113038991888536552793096246)) (node (node (lf 96217938911371) (lf 131955086458956) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091053) (lf 134152767569976) (lf 16980091053) (lf 16980091053)) (lf 17114587351) (lf 2089087)) (node (node (lf 123158188507292) (lf 1130533258372415502) (lf 123158188507292) (lf 123158188507292)) (lf 48933166964745) (lf 9076870068535266164902) (lf 3178833)) (node (node (lf 12819226791) (lf 1130522266074546232) (lf 12819226791) (lf 12819226791)) (lf 14027415751) (lf 140203907735783) (lf 2031736))) (node (node (node (lf 1543626759) (lf 98967589650476) (lf 1543626759) (lf 1543626759)) (node (lf 8120705081) (lf 8560226073697495678984) (lf 8120705081) (lf 8120705081)) (lf 136354006221000) (lf 135805189939383)) (node (node (lf 3557007381) (lf 9297978762848117375020) (lf 3557007381) (lf 3557007381)) (node (lf 17114341567) (lf 127556637229126) (lf 17114341567) (lf 17114341567)) (lf 1013431976714764496) (lf 3547567)) (node (node (lf 100617059360903) (lf 1130533258775068692) (lf 100617059360903) (lf 100617059360903)) (lf 128107132035271) (lf 1117024664621465800) (lf 3539297)) (node (node (lf 16107700398) (lf 1130537660042870852) (lf 16107700398) (lf 16107700398)) (lf 53331750395977) (lf 1657386792662171752) (lf 139648580960286))) (node (node (node (lf 1122313) (lf 136351119769646) (lf 1122313) (lf 1122313)) (node (lf 1548467) (lf 90169885884436) (lf 1548467) (lf 1548467)) (lf 2056403) (lf 66528305946681)) (node (node (lf 118209782210711) (lf 828747552714588168) (lf 118209782210711) (lf 118209782210711)) (lf 1613893) (lf 7852564517) (lf 3408159)) (node (node (lf 7046897701) (lf 16845553686) (lf 7046897701) (lf 7046897701)) (lf 7969930299079227113608) (lf 68726792233005) (lf 3482023)) (node (node (lf 101716973740181) (lf 1130533263338471512) (lf 101716973740181) (lf 101716973740181)) (lf 14430134419) (lf 16443662515) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 139654083887216) (lf 1204357) (lf 1204357)) (node (lf 65424633258007) (lf 1108016360619688046) (lf 65424633258007) (lf 65424633258007)) (lf 119311441748119) (lf 1135043461982863540)) (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (node (lf 8389107765) (lf 118758396592166) (lf 8389107765) (lf 8389107765)) (lf 16980353181) (lf 2089211)) (node (node (lf 10551960982613777399830) (lf 1130504670935449612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15503909063) (lf 7986798631) (lf 3522881)) (node (node (lf 12684992653) (lf 1130531060959739942) (lf 12684992653) (lf 12684992653)) (lf 100344827939109294114897932) (lf 8855504637150434525356) (lf 1277980))) (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 9076626821371245559816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1777753) (lf 140204444672231)) (node (node (lf 10671480967) (lf 131955757547606) (lf 10671480967) (lf 10671480967)) (node (lf 4362592303) (lf 8560181070686570725444) (lf 4362592303) (lf 4362592303)) (lf 17114587295) (lf 1148555360443678910)) (node (node (lf 10773348927599370608644) (lf 16845488142) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 44535120437257) (lf 7584161865) (lf 3424597)) (node (node (lf 16040583343) (lf 1071957876786708536) (lf 16040583343) (lf 16040583343)) (lf 16040730767) (lf 16175194287) (lf 95667980976156))) (node (node (node (lf 4764917767) (lf 117659287601196) (lf 4764917767) (lf 4764917767)) (node (lf 136902151184565) (lf 127552476479496) (lf 136902151184565) (lf 136902151184565)) (lf 680011) (lf 9150697582724241866934)) (node (node (lf 85771907383428) (lf 8855355999663247949896) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819226783) (lf 129756331606096) (lf 12819226783) (lf 12819226783)) (lf 1925349) (lf 3244301)) (node (node (lf 100067236438150) (lf 16845537300) (lf 100067236438150) (lf 100067236438150)) (lf 128106595147913) (lf 15906726091) (lf 3260771)) (node (node (lf 11289920813158069854226) (lf 1130531063107223622) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1513271052884082760) (lf 16175194349) (lf 138550008840236))) (node (node (node (lf 109960357789828) (lf 105565196386356) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564851) (lf 7305739397988488773654) (lf 1564851) (lf 1564851)) (lf 9224371956932425629850) (lf 136905775554793)) (node (node (lf 963870385950048390) (lf 1130512367248523272) (lf 963870385950048390) (lf 963870385950048390)) (lf 112713432342661) (lf 15638241445) (lf 3227943)) (node (node (lf 11745468587) (lf 891802896575283236) (lf 11745468587) (lf 11745468587)) (lf 8560262142083443753096) (lf 132507057873069) (lf 3449251)) (node (node (lf 103916265447573) (lf 1130538760896692312) (lf 103916265447573) (lf 103916265447573)) (lf 5973254165) (lf 9224480056519836713138) (lf 138550679928886)))) (node (node (node (node (lf 80273610948740) (lf 86871887822876) (lf 80273610948740) (lf 80273610948740)) (node (lf 101717107957911) (lf 16846323828) (lf 101717107957911) (lf 101717107957911)) (lf 119311441649815) (lf 2023543)) (node (node (lf 774704907278172292) (lf 138551351017536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559221) (lf 107764488110136) (lf 12953559221) (lf 12953559221)) (lf 8523604055) (lf 14020088513050675216444)) (node (node (lf 12819095695) (lf 1130533258238197772) (lf 12819095695) (lf 12819095695)) (lf 1646665) (lf 15638257863) (lf 3227973)) (node (node (lf 1433647) (lf 16845684774) (lf 1433647) (lf 1433647)) (lf 130306960629957) (lf 1957999) (lf 1474612))) (node (node (node (lf 11074183301) (lf 105563719991326) (lf 11074183301) (lf 11074183301)) (node (lf 3825655861) (lf 7969876220142187741192) (lf 3825655861) (lf 3825655861)) (lf 8120967257) (lf 136905775440055)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (node (lf 4228309023) (lf 114362363281476) (lf 4228309023) (lf 4228309023)) (lf 12986944728738600517712) (lf 3187075)) (node (node (lf 125906229436549) (lf 1130494775867523092) (lf 125906229436549) (lf 125906229436549)) (lf 57730333810761) (lf 136904835915977) (lf 3391835)) (node (node (lf 8781505959233624260750) (lf 16845832248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16040648847) (lf 16040911023) (lf 94568603549726))) (node (node (node (lf 11208302727) (lf 139649520484396) (lf 11208302727) (lf 11208302727)) (node (lf 136352328261814) (lf 101164465455116) (lf 136352328261814) (lf 136352328261814)) (lf 1810635) (lf 66528440393833)) (node (node (lf 1237015) (lf 9298276037806919712880) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 135254426697816) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990891) (lf 3277079)) (node (node (lf 1035927981531652230) (lf 828747553654112278) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128107668906181) (lf 9224444023324234301610) (lf 3309929)) (node (node (lf 12282388627) (lf 1130537660177088582) (lf 12282388627) (lf 12282388627)) (lf 15101206729) (lf 132507057856721) (lf 109962840309806))) (node (node (node (lf 1006739467) (lf 131953475846196) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 91270471270436) (lf 1466539) (lf 1466539)) (lf 6510321693) (lf 136905775325369)) (node (node (lf 1286299) (lf 1130531058946473992) (lf 1286299) (lf 1286299)) (lf 125357748953220) (lf 16443547845) (lf 3359023)) (node (node (lf 15772016811) (lf 1071946881670430756) (lf 15772016811) (lf 15772016811)) (lf 1925323) (lf 139104396091621) (lf 3391869)) (node (node (lf 103915996881045) (lf 16846094424) (lf 103915996881045) (lf 103915996881045)) (lf 12544200349672228290580) (lf 68727597867061) (lf 136352327729216)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 100617327796375) (lf 90169080578056) (lf 100617327796375) (lf 100617327796375)) (lf 135804653068487) (lf 69826975260759)) (node (node (lf 1171471) (lf 136352864600136) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 9076734934150581715000) (lf 12685058221) (lf 12685058221)) (lf 1843423) (lf 1139548161054703804)) (node (node (lf 15101075615) (lf 828747553117241358) (lf 15101075615) (lf 15101075615)) (lf 40136939708425) (lf 16040911015) (lf 3260743)) (node (node (lf 11142328850567594852390) (lf 1130512370469748792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 8707800064226900869260) (lf 110621361578709332567834670) (lf 1671244))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (node (lf 8120639543) (lf 7969885227341442498568) (lf 8120639543) (lf 8120639543)) (lf 136903762043081) (lf 135805995245751)) (node (node (lf 14161207443) (lf 139654620758136) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 7969930297422576746566) (lf 8523341855) (lf 8523341855)) (lf 1585320401323098192) (lf 3416479)) (node (node (lf 125356406513796) (lf 1130512368053829652) (lf 125356406513796) (lf 125356406513796)) (lf 119310502125765) (lf 136905372803273) (lf 3440993)) (node (node (lf 16174817453) (lf 1130531062973005892) (lf 16174817453) (lf 16174817453)) (lf 1071978771065159822) (lf 62129856946281) (lf 112160789856286))) (node (node (node (lf 13355835527) (lf 109962840309806) (lf 13355835527) (lf 13355835527)) (node (lf 516139) (lf 129751768203276) (lf 516139) (lf 516139)) (lf 1827019) (lf 66528440295481)) (node (node (lf 118208171532435) (lf 1130485978969063432) (lf 118208171532435) (lf 118208171532435)) (lf 175926223028280) (lf 7852597349) (lf 3473693)) (node (node (lf 3825524745) (lf 1130531059885998102) (lf 3825524745) (lf 3825524745)) (lf 119311039013001) (lf 68727060930605) (lf 3244399)) (node (node (lf 1482805) (lf 13959913552) (lf 1482805) (lf 1482805)) (lf 132506252353741) (lf 1085498367919587536) (lf 100067638165556))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (node (lf 2056347) (lf 118758262374436) (lf 2056347) (lf 2056347)) (lf 8389369933) (lf 136904835801273)) (node (node (lf 1286173) (lf 1130538755527983112) (lf 1286173) (lf 1286173)) (lf 1468220762355195910) (lf 1892455) (lf 3359035)) (node (node (lf 11068532857727317475340) (lf 1130504672680280102) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 42336231399437) (lf 139104396091565) (lf 3506557)) (node (node (lf 9002857885867424759956) (lf 1130537662458789992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 65426915254343) (lf 136905641320629) (lf 131954818023496))))) (node (node (node (node (node (lf 1161938600137375748) (lf 139651667968076) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339772698647) (lf 15838961772) (lf 31339772698647) (lf 31339772698647)) (lf 103367511432038939215151126) (lf 139104664461493)) (node (node (lf 81000834017453136196747268) (lf 138550679928886) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8389140541) (lf 7674728331454972461094) (lf 8389140541) (lf 8389140541)) (lf 15101304989) (lf 1024123)) (node (node (lf 8117414155484147122316) (lf 738675560435449868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13490512007) (lf 7449927751) (lf 3408193)) (node (node (lf 15906218155) (lf 972868789379727398) (lf 15906218155) (lf 15906218155)) (lf 59928551661581) (lf 139104127393965) (lf 3473791))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925158) (lf 7231952413996934955016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076770979996205891734) (lf 140204444672243)) (node (node (lf 10671480971) (lf 136353133035596) (lf 10671480971) (lf 10671480971)) (node (lf 16980091037) (lf 135252279214136) (lf 16980091037) (lf 16980091037)) (lf 14967038111) (lf 14093884496544902398014)) (node (node (lf 15033958558) (lf 1071941932995690510) (lf 15033958558) (lf 15033958558)) (lf 57729259986953) (lf 1908841) (lf 3211601)) (node (node (lf 11745419407) (lf 1044936279022436408) (lf 11745419407) (lf 11745419407)) (lf 14966988999) (lf 16175194343) (lf 2064508))) (node (node (node (lf 2617368583) (lf 100067101294636) (lf 2617368583) (lf 2617368583)) (node (lf 106115288719541) (lf 114358336749576) (lf 106115288719541) (lf 106115288719541)) (lf 136354476007624) (lf 9372063017957968363734)) (node (node (lf 10182836931262867980292) (lf 9298023798844391161900) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819292335) (lf 8560262142076933308496) (lf 12819292335) (lf 12819292335)) (lf 843877) (lf 3383707)) (node (node (lf 127005875364007) (lf 1071941933398343700) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614601) (lf 1117024664621449416) (lf 3162467)) (node (node (lf 16107700396) (lf 1130538759554515012) (lf 16107700396) (lf 16107700396)) (lf 62127843418185) (lf 1657386792662171728) (lf 95669054717996))) (node (node (node (lf 1188989884648439812) (lf 138550143057966) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548459) (lf 101165002326036) (lf 1548459) (lf 1548459)) (lf 1728667) (lf 66527500640313)) (node (node (lf 118209782145159) (lf 1130504670667014152) (lf 118209782145159) (lf 118209782145159)) (lf 5167980613) (lf 15906709733) (lf 3490079)) (node (node (lf 7046733833) (lf 747687708499165220) (lf 7046733833) (lf 7046733833)) (lf 8560226109437932765320) (lf 110016382146554406048989228) (lf 3252619)) (node (node (lf 99517816152213) (lf 1071975468972752984) (lf 99517816152213) (lf 99517816152213)) (lf 16309182611) (lf 16577880275) (lf 105565330604086)))) (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (node (lf 65424633159703) (lf 1130538762373087342) (lf 65424633159703) (lf 65424633159703)) (lf 122610110881991) (lf 1117027414004498612)) (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094009373) (lf 127554489745446) (lf 4094009373) (lf 4094009373)) (lf 6510338135) (lf 2056435)) (node (node (lf 10551960982613777399822) (lf 1130512367516958732) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14430036103) (lf 6912794663) (lf 3547567)) (node (node (lf 15906218125) (lf 1130533259983028262) (lf 15906218125) (lf 15906218125)) (lf 130305886871749) (lf 9298240007368015970476) (lf 1294366))) (node (node (node (lf 10000375941) (lf 94568603549726) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 101164197019656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288983) (lf 140204444672215)) (node (node (lf 11745222791) (lf 136353804124246) (lf 11745222791) (lf 11745222791)) (node (lf 4362592287) (lf 108864805060676) (lf 4362592287) (lf 4362592287)) (lf 1843297) (lf 1148555360443547838)) (node (node (lf 99517413499013) (lf 1130485979774369812) (lf 99517413499013) (lf 99517413499013)) (lf 57730333745221) (lf 108807751488355205487820872) (lf 3539285)) (node (node (lf 16040452239) (lf 1130534360702631992) (lf 16040452239) (lf 16040452239)) (lf 16040681671) (lf 17114718443) (lf 109961632350236))) (node (node (node (lf 4765048839) (lf 131952938975276) (lf 4765048839) (lf 4765048839)) (node (lf 105565532897460) (lf 134149546344456) (lf 105565532897460) (lf 105565532897460)) (lf 104576584825608356753915930) (lf 9372063017957162926262)) (node (node (lf 98966516703378) (lf 8855401035659521736776) (lf 98966516703378) (lf 98966516703378)) (node (lf 17114325167) (lf 127557845188696) (lf 17114325167) (lf 17114325167)) (lf 1990885) (lf 3162383)) (node (node (lf 126456052433063) (lf 738675561106538518) (lf 126456052433063) (lf 126456052433063)) (lf 119311039013061) (lf 15906726059) (lf 3342691)) (node (node (lf 12282405043) (lf 1130533262130511942) (lf 12282405043) (lf 12282405043)) (lf 14027432137) (lf 132507192074449) (lf 139649520484396))) (node (node (node (lf 109960357789828) (lf 109963242962996) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564843) (lf 101165136543766) (lf 1564843) (lf 1564843)) (lf 794717) (lf 136905775554777)) (node (node (lf 963870386419851398) (lf 1130517864806744072) (lf 963870386419851398) (lf 963870386419851398)) (lf 125358017413317) (lf 16443613413) (lf 3326247)) (node (node (lf 11611234443) (lf 1130512369127571492) (lf 11611234443) (lf 11611234443)) (lf 1679563) (lf 139104127639757) (lf 3187075)) (node (node (lf 101716973625493) (lf 14496235547) (lf 101716973625493) (lf 101716973625493)) (lf 7852466197) (lf 2007157) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (node (lf 105015777091751) (lf 16846340214) (lf 105015777091751) (lf 105015777091751)) (lf 135804250415255) (lf 69827109511255)) (node (node (lf 918828891447050372) (lf 139650862661696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953559213) (lf 9076689898154307928120) (lf 12953559213) (lf 12953559213)) (lf 6376054815) (lf 14020088513050138345532)) (node (node (lf 8191210140077751713934) (lf 10403020812) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535120453701) (lf 15638257831) (lf 3162439)) (node (node (lf 61026049810447) (lf 882806692436803640) (lf 61026049810447) (lf 61026049810447)) (lf 130305886822541) (lf 69826572574767) (lf 1490998))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136309) (lf 8560172030501967134728) (lf 66524279136309) (lf 66524279136309)) (lf 12691900407449987498056) (lf 136905775308983)) (node (node (lf 3422724115) (lf 136355548954736) (lf 3422724115) (lf 3422724115)) (node (lf 8523341879) (lf 8560262135479863541828) (lf 8523341879) (lf 8523341879)) (lf 1585320401457348696) (lf 3195139)) (node (node (lf 98967590576260) (lf 828747553519894548) (lf 98967590576260) (lf 98967590576260)) (lf 48933703852041) (lf 136905372803301) (lf 3318163)) (node (node (lf 12953444525) (lf 1130512371275055172) (lf 12953444525) (lf 12953444525)) (lf 1071978771065159878) (lf 17114718383) (lf 95668115193886))) (node (node (node (lf 13355786375) (lf 98967723868206) (lf 13355786375) (lf 13355786375)) (node (lf 136352328261812) (lf 114358605185036) (lf 136352328261812) (lf 136352328261812)) (lf 2056413) (lf 66528440393817)) (node (node (lf 47832447049751) (lf 1130480481410842632) (lf 47832447049751) (lf 47832447049751)) (lf 1441187619047702584) (lf 133056612319460) (lf 3375389)) (node (node (lf 3825524773) (lf 1130504671606538262) (lf 3825524773) (lf 3825524773)) (lf 119310502109321) (lf 1941613) (lf 3244397)) (node (node (lf 16308953267) (lf 1130538759688732742) (lf 16308953267) (lf 16308953267)) (lf 16174948553) (lf 16175177961) (lf 131953073193006))) (node (node (node (lf 9597722763) (lf 136351522422836) (lf 9597722763) (lf 9597722763)) (node (lf 1466523) (lf 101166076067876) (lf 1466523) (lf 1466523)) (lf 761933) (lf 136905641238745)) (node (node (lf 1302683) (lf 1130533257969762312) (lf 1302683) (lf 1302683)) (lf 125358017388676) (lf 16443547813) (lf 3277107)) (node (node (lf 1053937981860438154) (lf 11007123492) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1663115) (lf 132507057823949) (lf 3416479)) (node (node (lf 134702322458773) (lf 1130533264412213352) (lf 134702322458773) (lf 134702322458773)) (lf 12544308438262711205908) (lf 8121131061) (lf 138551351017536)))) (node (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418967) (lf 6789149491433807593480) (lf 135801968418967) (lf 135801968418967)) (lf 135804116066455) (lf 69826975260727)) (node (node (lf 9961448981879698046982) (lf 138551887888456) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685058205) (lf 114361557975096) (lf 12685058205) (lf 12685058205)) (lf 17114603743) (lf 1139548161054572732)) (node (node (lf 15101075613) (lf 1130522263255973902) (lf 15101075613) (lf 15101075613)) (lf 48933703852103) (lf 16577781959) (lf 3293511)) (node (node (lf 11745452199) (lf 936849887965347896) (lf 11745452199) (lf 11745452199)) (lf 8707854109071898132620) (lf 13503521126143666995246) (lf 1753174))) (node (node (node (lf 1006706695) (lf 136350046027806) (lf 1006706695) (lf 1006706695)) (node (lf 4362543157) (lf 8560181037701221892104) (lf 4362543157) (lf 4362543157)) (lf 136904298930377) (lf 140204310323415)) (node (node (lf 14161436819) (lf 139654889193596) (lf 14161436819) (lf 14161436819)) (node (lf 12953575607) (lf 8560226107782356140102) (lf 12953575607) (lf 12953575607)) (lf 15101321433) (lf 3449251)) (node (node (lf 1026919682631049348) (lf 1130522263658627092) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128106595147973) (lf 1117024664621465828) (lf 3473761)) (node (node (lf 12886327468) (lf 1130533261996294212) (lf 12886327468) (lf 12886327468)) (lf 1071978771065127054) (lf 62129856946257) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 112161863598126) (lf 11208417415) (lf 11208417415)) (node (lf 417835) (lf 135249326424076) (lf 417835) (lf 417835)) (lf 2056415) (lf 66528440164409)) (node (node (lf 118209782145171) (lf 738675560167014408) (lf 118209782145171) (lf 118209782145171)) (lf 175926223011896) (lf 7047258181) (lf 3490077)) (node (node (lf 7046897703) (lf 1130533258909286422) (lf 7046897703) (lf 7046897703)) (lf 128107132035209) (lf 62129722466349) (lf 3285391)) (node (node (lf 64325255864357) (lf 16846028880) (lf 64325255864357) (lf 64325255864357)) (lf 1080987069898653896) (lf 7986913395) (lf 105565196386356))) (node (node (node (lf 7453250302387237781643) (lf 112162400469046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150015983770) (lf 127554355527716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6241755165) (lf 1121531563521933496)) (node (node (lf 10478164998020038606868) (lf 10402988040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1468229558448218118) (lf 7449944167) (lf 3506491)) (node (node (lf 11068532865973856059404) (lf 882796796832153638) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 59928820162629) (lf 132507057627309) (lf 3539325)) (node (node (lf 9002839869819446395028) (lf 1130538761970434152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 48934106488855) (lf 139104664576181) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p18983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fd60a680e501652fce02a81a702a12fc622a83bc97df16f42974bab89e22eaa5f6c1c515be071a570c2c715c12c9e02a8b268ddf1c0c3774beb80a601a25f4c02910692f9e109827e97cb0dbc1cf4be3805a0d5c5a44ad78a962b5a5f0c05301da00340344bdf80aa01a241ac05500dd088e11188348d6f1adc38c4bdd88c610aa5edc19501412f6610d8bd78a42053a5eac36f076d2f4e1f9873b0e571ddc3954ba98a9e2ea25e8c2a104fd055602f822302a92f3e054801497370ffc1804b8b84322be2595c50117152c9e2908b9a883b16dc5934419883a10621d9c3b308d9107e030841f06251dbe2488b2a877f17442a043bb877611741df46cf8ede1b3a3aec7670eb92e562758b94979b044407446fd8f061bf41304bcb85c6071a5e4c4d10a7d2f1e24e84c4978b06dc09044c7898e0bfa5e1c6cb0e061c8417e4bc18c6e08aa5dfc637084d2ef6289853e96af118c22e84208ee300a403447138e261dc40278b569777009c0344bb9804e01aa5dbc46308412eae0198baa976b068413f41ed832a167a0f2c1ed03ca09fa5d9c36f07792ec62a48566975f02d406c4bad820a048258dc1a716352e862738ba097570e5c1794419883211b2283c50705fd2ea60d0818700f701ec0bb4ba78c4e135a5d2c043171d2e8e2f2827e968b0b8c0e247498ee21d2426446998b12163434c8b449743175c29f4b9f8a2a0cfc5cc4b578e322d5a5c9c0431726019a5cec4e70a7d2e6e10d8152885310a42c44b9989d6150a5cbc17504fd2e5601b8b949647145c5914b9586aa0bd25c9c6cb0e061c845ab4b91820a00bc0664b8f8a160ff41804b8d83522c6a0c6c31500e106160c6818504fd104626a85b8881b1044206846c97170bfc5c4cb4d0ea110a626a860886830d045a74427884e116c2144405888e0c0c221422d8a161014180422b845609b41164b87804e2d7a5c2c4e90cf2150a5c1c60903a6163a5c0c02b00ae01ba04fc09f0dda1b463b386d096ff134c20a831296fb00240744b7b89a6069c36ac05b02a109963af86d484070d8403841ff840609940ff4b7981e61a2424882bd0d4e1b7c0864b7789460c0c2104af980c62be25bac4a90b521aaa582c2cf16092dce22b845105961aba077c02700d2003c04b40eb81de00440754b71847e18325b7c031026d184e1578493167108d611a823f10f9183643b824510d9164e1b783b88b1f184c267860c899b164c266858e96db0f6c24183a28de71d94379407d877e0edc03e80b296d701dc04a4b69858e08925b3c0b901d12d962658b63899a16e25b0c07701652d7e03b809696bb09fc327c5e903b5192e32584d30c9d055629081548e03098438787008c37186c30b888896b71924323822308452d660b7801496af143c17f4b55809e0c025a9c1cf04fd1f9628e84d6817b02f420683e88edb17dc2f987e48e2f1c5c3b786c88e5b1db43964b5186ae2d3e01682f48eeb135c34785e708d91dae288853e8d7b1dd435e873b096d1afe35f876a969b1dbc38b4b4b88b211ac1cd4b4980a601aa5a3c79f0f2e035c3c74b438d1e2d0a374c4df06560ba2366c6cd0dd12d160c3827e9687178c2364b4182da01ec05940cd8172033204dc4ad05a21ac204cc0990016026a59ccb39096d2cfe34684a50c861aba58ac2ad16292cf614885650d2d2cee25c8b3985b62cde3a087430e151a8634682c5093e1abc28c829b090a1a84225c54b01a50e3624f8b3287170e2c225838c966b11bc21984b296671a3416286b0966303c425b83ef01fd2cbe24486a0965b0dd434884a90b5e1ac4137855481a71a2c34f86a10bc213bc26b40cf819e00340694073805613dc0f8813c80e301cc00480708d73014c03846b7800e1ae435b4b2b89721aa4594c4bd0e712c9e16786b2964b13b42a04b238432054a590c2cb0d592c7e2918150963b152c0c94b1b8a2e05420d8c07b036202ca588cb1110b9121e093848702412c660eb827e962f073c1134b15850e0b6a589c03701a11ace34686b292530bdc1e782f48da71dc436947598ede1d621d3c3a5074e106c23649279252249c2364b118b2e2282579c41506860c4a03fc0fb00fd06960d2819f04fd1cce3af87328dc72bcc3714b0f89060dbc1e8839a96172c2c37146c78dc61b1c39c84b88ec31d842e44b0d8d1a055428e85210d6520d62908152903f20d408d881e96171e0c39c4b09823a047c40a4b0795ea12e2582c68d095216dc3584b038a460552580c48307b60e6a366c7670d991d5e3b3875695ff120c1cd4afd8d161a8257dc7710e252be629181528e631e0c3984af78db21cea378c7770de12bd656c873a95e71e0c3b94af189120e82356c68d0d592bbe38987710ea5232e15882bb11952bb62fa828d0d291d8e2a5858a8a8f1d8c2e345458a8a132c2a3478185ba1df23b1c7810f061d82360c6c10ec52bae25e877295d308bc13a81b495cf1a2c15285870d451d1e343874695cb1c1c36cc7770db12b8e56d82d68df31ddc37c440787c2101a570c1cf15bf05b414e827e95bb03c424080fe95b72b64383474789021a52386c4f505e91b16362870c8d6b1ad43a384c88deb1e0c37a4ad98eee1dd2373c7830dc51b7e3c486c38e861b9a25ec7830f0112ee16d82df8f021e0c38242dd8d861b7a12cc2df04b20b72224c4bd089212ea56bc375076d) (ReplayFast.packedGroup 6 0x19e62a5851d04e209dc273867918221f9431582288723139c2a0435389e200b41a9839099eb16541db4c73893231ca33cc4e704ee119c2a58c1109ae19e433985ec99d7139c13484590a82151426886770d3e1622483c26904ee3174675803503f9006e00d8019120d1f1e04287c699e7010c1804cf181f203dc20a80e887230e4417947178e2e2e922a1c3550cfa150a4b5c0f501ee130c09148e991d200e401688de91d323a4015896a99df124c12d4ced882608a2675c0f901f60052674c085020115ae2b5857709ad339e153848d19962bf42fd8ce098070f5c18180b118051546348855108d9339606e80e30029338e223842699c315d42b484d699bf17fc30384d699bb12446328b29096d336e26984cb0c1d319615b8c6499b313d462182f519af023c0834cd588c61174212425b821e060658584b682fb060412d817c99a712f437382bd196a043c2ca809d078133462518bdd07812ece1e98bb2957f2acc522831d157d333e196832b1499333655a8a3906722aea665c2a70d3d327e2468c9e9993128c18783c08c5f18bc25286ae998f18bc5ba4c7580ba0c4a39bc47118ea1cda662c5ab198919ae120866a998b0b3c3584cc385be1a9a660c48515f932fe239870e81830f940604cbd85362bf265dc05b029932e60b5855f010a05fa65bc597196b0af424c86a899670ddc03f45478ab60f242a34cb189e604ea63dc0c318f532be34f8afd09ab13bc26a858c8823134c2084cad88fa1a5a655c4a9166532a62798138994f05ac3b9877b0dea1bcc360819d02f6056c2e24ca588de10d42594ca389ee13cc3514c6589223192650c16b02fd327e1538afc993b11f439b4c9b81860fd264cc6030d3d2da60a28b688adb15e42b684d6990312546404c9785621a9a64ac28d0bf21a52644c2a519110b5e11f82d69927165c3544c91839e07f2647c4f105e92b8e5718694991b2b6c34b4c8b88c60e7a644c48518ed321e28e814e990b1d2438c4c83897a1aa2397c6e10e5d320630b86a698ff14ac2e4466b8bee19aa63ec30d09ad31ee2f781fc842305041084c798b2e151a63bc57d15f931d63be87030965151e2a386a898e70af43538c718dbe043a637cb430c1d31b63c28ad90e1d31ae23c85f30d2931a65758694871702141c54c678c461a9a632c6190d4d318e0e586fc87170b9c23b8c63071511de1448477010a03140814c638e461b72630c4f7027104de01a813698bf035430a822898bb13b409c4c5b858e2f9c0da4c5989da00ac09d4bd18c1e18240e78bd098af127c35745cf8b9e15020d9c05b0365135626a860e98ab00c409d4c538a221502628c2e30986049a627c5e503b5313619e82f4989713e401c82f698930b2c3574c47834e0702622c0b903de03420fbc03503ee30c2577caef05d1103e27c803905e91026207840908d911062618440988700dc38643b387620eca620c1ef02790bfe18e82fe86a3176c1a88540987f0dc42aa4c3d8a2a150261dc1cf045130e60198c3789d60bd261ac67d06b61512619c03f0a0e1c5e38b8066986313dc09e4c2f839e0b1c1144c2d88a21092615c4ed027530a60158bea984f0d740384c2586be176c2a04c2389f204ea35bc1890275007e05a8075003e1adc5cd4c2185c606fa60fc4a31765307602883a280d701440354c1b80a22eea1d1c02b00d10e761ce8455074506ce0d98782973701345cd47278bf6135a392c739096d131e0118381098d113e25b844f0e75131e1e687270e4a2bec5a684c69833073c0fc4c178a4205420bac17509ad3056255811680f3154c03c8176982722dc21888ac9823144427385cb0a7d303e1b78398981b0b2c13f4b8f81fa1cce2578122886f2e3c1fe871d0e6610da605c0fd025130262f383e8980f120c1cc46e980461ba2602c4ab0592045a003c0070141300e2d683ba9803073c0fd4bff8a2619cc2a14bfd83a203025fdc1d50181001e368800697eb0dbc1cd4b7180aa207a5adc7510a5d2cf62788be4966312b408b496f86e601fa4b6c96d12de11b2574c2c715d1131e26382e89613146c18946e987021ba2576c45b08c60ee240fc1a90f0714740a8476588a21d923bbc49d0b251da629183128ecf1454189476588aa0ee234cc4ef0d311d7e23a8b308e9f14845ad474d80be2fd23a5c05100d11d0e28883be8e830b4c5b847378d0e2cf2350c6a107191cd6584881e81ff03c407f410f81e6043a080c0f10201040e0788102821b03cc086410b81e6042a353c6890d4d1c3e3438aec8d2b1a1c34a46978d0e1a5a354c6890d511b8638786e08e071d0c3a046cb8e061b2a38fc7370e3d1c8e3b28722889f1ddc22746fb8f061bea0e6c75f03991ca63af87688dff1d9c39444c98e9e132237bc74d09911aee3a584c8889f1cd422742618dfe09820e6c6f70399001e35d800697f313542c545078092141a5bfc06116fd2e961928ba496eb1a345ba4b2f8d162cba579c06115e52c9628b8b248363016c0d840c181f203022f6c68f0bd91aae34686aa8d5f1a3435746b18d1a1ac2083c0f5020d155634885548d3f1a2c34f469d8d161a7234dc68b0d35045e07b81168d471a2c351474785261d1a111c05f04451076254841c883f147c20f4b2380be2c8a58dc05b16352cfe1658b3e81371a3404d4b0380c62c0a573c48915cd2fde13a826f044d)) (q (ReplayFast.packedGroup 6 0x279e13a819293c3064c0b681c48c6b18ac31a84d68b47168c2d384d693a3128c1de49cb8606109a4e0c2bb18f1131e18b84c68edf1a243b7495589ea25524ddc2bb192525061b78940880f123c203439389fe0e4a17fc04305fd0d462758350935b01645e649a7851e25da4b6c49912d9125615b849492cf12744b34931893a24c2485c2a1121523ce14988f28c5b12a431648e9890623a223cc4791929268e01b8c4c933f145c5d0422d809a08b24a8c4ab12a110a627a8428933700e46114997853633024c9c48d19951da6031876893171a2c07a82a70d4616042b7846d07c6135a4bfc2bd0dce12f424c896d021a185406a842492f711c41e484b892ef11fc674497588fe0b645728ce892e71dfc4b8c6c5162925b615e86a692d70a4c24086d915b203fc63d8746892b12546334969893e31224b3c36f07a20ef21eec48307ba13124aac2ef091633624a8c2cd0162045a4a7c491096d250659e839a926f123c23a84b68b5716ac04d493381ca3012498c48307a21312493c23904b1248625b891d96521a9a203c42f080d244625682d10d5d242e301869c920f16a404d48ff850e31aa479c481020118b62d9862d0d5523a61b783d1073d1b8608086e10efe1a5a472c3d9098919e633c83bc91c300dc64748df8b0e2cba3a1c5af09ad1c5e25781268d8f1b1c08746cf87a62f9233ccb6100ba0eda2cec62d174d0e561688b30871f0e3c1ca846c88cf15242ce4429806e0bda1c9c4db17dd0d06275834086a713bc214434d80c233c21a2c3cf0b25081e02883b8829f1e54062878c80cb137c174404b960e1a5a01fc24901d5007e018804a8037281c103835300361d0c00d85d709ce25fc0c580350272007c1a6803f0a7e09340e3403f8bae139c134845909a21a7c2c5401f89ce062c09c897f0d9200c42eb801f09a2162c2c6860316960f3c2a2401f89ce062c09c897f0d9200c42eb83910a7e180c26683cf1695006e23584611a0e03a40a7801f068a006a00fc14f0726139c2eb85170a7e0d4c30a8bbd0cda1b3c4bf818b0012241a00dc393029e274400f888101d201944f3846b1a0e11642308467124e0c541a988df003600fa0a7c517103e06a402f8679029d00fe01f87171419237e4bf80350d9200245c689e7128e0fb44e0439388c216540748d0708d60e4c1a2c34507790e4e683846b08c216541e0406581ea063c032809900660e4c1b246cf92ea28340b18bbd13591b2601c897e86a7007c47f434d803e09a413b836103fa062c62e4207940e342400f834d0323081c0c88352840f239410388f2869b007c138888112fe062c01a80310012005c01c881f069a176462388ff003e09c446f88e9007e23844f0891113760cc403a806718661b244e586cf17b62c7a470c16912610d361388009103e0d32440c01f08d609a422c827712d6342444084f312fe062c01a8031007204e41cd81fd11c209c4680890a91c3175c61e8677179109c613888f311c2057c472490b88d625ac440897f0012118468648e9935a05a44fc48df924205a448e48819a1225ac00f846b08c20d8468088df11ca081c44088f291bf25ac00f8d0906c23404235846111be22041a948df92d6007c68483611a0211ac2308191110303a41a483b886c30d8446f88e102ae2392032c0f501f601923a1c97702b2264a1a6c46108d634041de427184e20d321b0c36102c605744b3436192f605644b44353934e059c4b4419182d206421a6c9a702c225ea138c16902ba262a103c16502d2237a0c8c8f302c625ca074c5d70a2e0e42032c18f0129012e27981910275007e025801f00a6342407c80f508c2116407b80e9196201c40918439098a34441118cfe803f342400f80291a26012e07a846108b203dc038812306be0d84262401f9282080c0328d09003e0d4c1ac834d00960154687404b88c2119c2118d0904e209dc112804b1266081c0ab874311d20ffc44048e988d6118422c8467196225b23a1ccb112e10d4e03284e708d61184036805100ae1d0c1e0404b92a2055c658894e803f012c41a801f12f5012e4d1893706b2346200fc9550096268c49b806d00a2015c48e899b0a1e24c41a98bab133e242c18f801e80cb34240168ceb11d20194498c937132e0fb44d148e999d6175c27380f508c2116407b85170a820d7c262812280cb00b401580651a2a25c449883ed11d134560ab893299d7009c2eb802d08d611644b58361073633aa4a0cd091a2a00ac4a08cff99fe269c4b98157131533fe67f816502be259a67fc96902b625ea4a0c02d16e2250468b89371a3633fc4d14d1b805a34661f689969a2f2dc4015806502ca24c44748cff07da25c24a0c94119ff25ac67f4941937625041f689e09a2b3424689cd13134e32c44b9815717be262a689cd091962344c0b2815b17be25ea689c96902be2f7c4b34d1188c2119c038834706ba10825dec673177932c6015897e987b175c273858c930f175c2738c3c92ff062c6584933930e25fc1f689329a1f11ac2308b1b171a0f0261ac5db1869150e27585429a1b207c1de4d0b813a0ee2684c2e319f1341e07d80f700b6069c0594d01834e016c40f8d009a0b12640874d038a3e0c4a680c46b08c22c7c1db4cff88d611840388cfd86960eda67dc48105261a5a58fc063163d33e607a80f7024133de07a80f70245) (ReplayFast.packedGroup 6 0x1f325decd7919952cb60078bbc8a530f1c2944ae5934e2b946be417d810a157c0be89a68adf18b42548dbb0ade2cb26ddc7271b76098c3574977810a157c4bb4db589de16326b6c4591b6a006a5b1c76b0a222d8a503c9bb15d6281a115c151045532a624680d28ec7139c3b1460b89ee182a630c36f079e0e6210fc2a71ad9084610f8210986330c409e84f30d391ab627686ac8c9f160c300869c847b3184654869a842302ec327419d828208f40ce8210988f114c5bb425f8546311a0f1c15b148905ee0f1825f02f537766308ca90d39376e0728bc09bb30a1c34b4dd787c611b26eac62907c610826e9c51f0ee936ae2518dab13a12ba604e8ae891bf0a9446f4dd1854a17ec34f4dcf854a09fa6e6c4f30b110eb620b83ac98c70acc63145eb8bd60f940ed422783ae089a5f8c45117e1076634781d904fd372e2f2860e9b930a046e14dc79b661e0423c43ad875a30526e2c4cb0b71370e1588dc184820b626dfc57b0d3536f638284bd190136e637384bd1a0a32d404e8db89b771674690c4891a4134c61b781a91aaa34c41de4ae981aa18542ca8ae89b7316540da4db78bc219226dac557197934862c086010d352cbe1658d208e4f1224597869f0ade16043934ca18a2a135a4bbcca119b225da675c2cb19d52fde276813c833f067c5fb4db3851611ec06280fe9b630aac16c4a0d856a28326d7c6d901fd36b60b38aa28b9306bc08b42d5850e172416a4da1801a00440344d37806230c2017c031005e07e20bdc28302f5025e6d08d37012d36ae1e0830307bd36a62a683c09b4f0a8463c86a29b4b03346c64da383fa00d40fd420b820a082a6d0c00f0012025a6cfc499057a0432682c2bd1a0914ce1eb8533060a0d9a6cecd8d005607e26b8cd710369366e0da8af91aa928962d68bb28b6f057c512441d895a02c44a8836f0b6e10746ccc3bd1aaa0f3c20f4d9782e6022c4b74d9589da13a40ff4d938606346e2518d1a9b2303845b44135819604d40ff4d8f82e632ca359c4a50d6531c665a82bd093231c26c6c1f91af204ea2c5c4f30b15362e0e786050bfa27e25cbc691172d36262d885b509ad036e07080db0029083615b849912da08340864bef8d1e2fba6c3c2a1193136165dd8027001e02526b6c48d193e35b42a5809a99af122c14f8cd69b071dc45dd81069b030f942364d7f839e31e216fc2df1afb0a0c16d4d7b89463552698c3cf0ed131f61de83bb06ea31f262ac2c91a61082e6bc8c5503f1066e105819a98bf126415e86e7097a317a6bcc1f909ee07f26bbc61508552c1e0e78b0684c31b0c1304c7983f613cc63c437386e609fa6baccd902fd35ce15882da9a2f00cc5b54ce9894e045a56dcb6100122daa2e4cadb0e8d14a629485c894470c341db4a1f858a33a250cc3d71a2d1bce50f8a1902ca288a0bec6dd0de605f2577c38715dd35c657c83c09adf32cc2da8015029206d26b6c911013614640694d2f97d634bc0344d6b8a3a16e26b4c5170a7d359e007814c9acb022403f4d638c2e31ca56ec29315b9358618283ba9abf0f8c31485fd18f535762b68c4d09ad1b7e15e84990dbe32d26adc31b14753566229810698670a4c61946e1852612043704d5788a211541e04d5586de0f026a9c3031aa3128c1db4d4f936a28040b289789a9b26d4500816912011b5629086d49a9701446a580688d5b14fc3b585130d59352e00580b29a9312a431687430d61125e24b82bd092a035c36f4d47954635166a1815f02ba29320f3c1e704fd350e5428a2502c629d26a0c29d025e032c0fc4d3f8a3210443244d3d80be207a69dc059168134e60298051022d34de00680ec9a6b18c44884b3196621dfa699c3eb152934c631b80e5045134be0288c149a5b11f41c1869696b71ad45ad4d2b80be3342694c0090299349e049848b17c93496253853d087a0f5c181836b06c600b40348053015a346e57684229a03073c6808ae10d1e346a619cadd0e8e030c6194d23850e1a52690c6430d65347e30189929a3b15f44854d118b2a344268dc1cf15c20b1c34889f89a3314643284d178a7a0daa586c2d1095a321c5868baa99d316a46744d1589522eca689c57b165d344604e8bb29a1f0c0c1dd46df8dbe043262fc96d18be0432684c4ab0b5a3422686c45308c60e82684c0b117650b3e2db82ce9a0f1a440b8827e9a030a74098860503f533fe2ca809d19e3128c5d94ceb8c623252623c093188d33a625486b0996302b465841c983921bf25e7c0af179d074607c81d115bd02ae240829319d203fa052c0ab0149335e0658cd699d31e043a34cd98de61b722bcc29d0af204c40c94ccb8c1207f2660c0c901960052658c0a700292c360aa8b0d00b60e52656c05f02a1325625486ae992709d413381fa814b029400a4c7b83a617b263cc1fb03fa00d409d434f87420d3c1cf42cf859e2eac633c16d0162254411181b4989b0dd42aa4c4983a20052623c48b020d30ce2f78200974319045d0437386e20dcc0bb4c23806230aa5f7c1d304fd279e4f3820097b709fc0b884d6979b1d445a68506979300cc17b4bbd802603b20cec25f03392eae25682d10d652e9e58281c4974318ec26b4b8d920e049a5a5c171187d2cf61e78be496631b1416d4b07859209fa35bc0310d6d283606b84970219281e2ad8cac93f3135c31a8147044d))) (q (q (ReplayFast.packedGroup 6 0x227c44c8db90ab61d8238dcb110f4510de27683150b9e010c03785db031a151419f83df0ca6283c25784c3086e27a22e7c90109da0be4234845f06be0c5453983c0862b14442e7418d8e8e11a422b858b18460e82037c18d00de0c54207871a8e8f11a422b839b003e0e62264c46908ae1b24612839e80df01bc18a84c88e43194c347868d13721bbc54c89c68ddf194c32e865513322a044e244c9881e2722037c68f0d2201bc26b851b09fa117c22b846904fa374c5c8892306560cbc19984df062a2e0447888ef11c623f447c83ab11b206643a3858b11ee15242cf875b0e92177c47d815f0c16239a037c92306560cbc1998315007a2e04477403d89ee13cc26f827304f20eac037803d00c2018c02b88dd11c623c447b88fb11b2140c1d488f90a92066426488fd1586089439044c98bbe083c26486ef028501be27b806f005600d447d83f111b501be03789009247257449188f5062a2e024aec4ed14dd248e198832d062a276c4f189a915e62e4c4ae8ac313fe2be44c6820f04f609cc1d483ab13f606d44918bc3833221625c9cac304e609e41178b1f12a23142579c415088126a618a89a917262bcc2918bc2972726a4139827917262f0e0ae898c8e431a3c346851f0e412e4e57c8ced0ed12e46348868f1c090bee1fe82fa96ab00d46224ac38d1e1a3433a8a9895031a3c3458a809533147c209864693af275432a89d68c171a3c34581f10cf6182a540c1f10c151c6e38d89d894df1a443478ca094cf00c40c48b5e94c326fc2c5c5d90b1519be33786088ebf0e1c174458b8d221a2c2c547478d221a2c2dd85bd11ee162e0c5858a8e43104c328471b93920c7448046cb936a197450b4673887a108232cc65d0cb6269226ec4df09ba2712036c29b0d3d015602a802b00d9012e1e4855b009518961fe850b0c490ffe0f78b6e86b30ac4239865886a3165c3b7434185221574025433f8a8a293c289854085fb0a842428c9883c31b6456c87030ebe1d1a0efc2c50d5d03661ae8bb880cf07c469b40418082019c52040a19a8605740ab8a1c80cf2abc1988ac280830104525831d1571010618c83251471006601081df0259000652786730a2619c45508a8100020064517834115320c7c5aa40198a260cdc05040018ce62a040008a2f00070d6403840018ce62e4453780410002295400c800300cd02861a88a9e800719c43398aa1172229bc0f08a9907fe01045e140018ce219cc5508b9114de078454c83ff00822a045338a6105fa1c6c38e87210da2099436580670002000c05080d9067e06541028bd71509299e3398a81067e2c6c542433f82b2309453b41e18ce62a04527866d067e0bd45528037007207fc5338a7703c221ba5c8ca810ce62e4454c833f083d2e46339866d154a19c45508223150a0fbc5338b9114aa00645c94c258312266a611c18918452a06336867315012d566128a9e8a1f143c5aa417d825605f2661ccc31ae52a063388aa11a662a9253cc1571441293e338866d0ce614ec27684eb00e2348c53c83eb149e2a040b18aa494f329e451c445b88b61312401c7fd078a200a716c8a5109e02144144e2b8866226a48ec491123929e653c8163152938a61e587fa9c4f1da431b8af89a472a8453e816314952bde57b84b48cb30a1c4a787bd0e761d1456c86c51a46196416c4e25850e15746468d7c9bff180c6ff4e238b8e3886360873e9c3f0a6c6894e1d88ea1e326e0c2811b81386e2478431096d301614580fe8dab1b546024e1985761ef2633c2cd18cd193e152864e9b1f02a46c7498b891a262a657c485195d334e24c8cd2809711cc0254e17880a0d9c22341d981f20762641c491190612da524ca350656292270ac2910d29384e22f83b89c2313d417b4e0f8922124c3e247818f023272706c05f16cd382e22f84690779382625184229997116c6654e0780c20c4a007c00f00120252702c52309ad1fa619c87e884db0e5c1364bcd88661e6a544c16702b22a225c4cbcd07250bfe1c98b8905fd380e3028e0293cf279c1784e03826213ea6aec4d702e23572700c4cb062537fe15086a2923b247425c4c8399061ce26fec491192d30161118c0517ad2ede5db83c09bf712441588283167537e624882b1167537de24686a29beb0d9c17584d69be70ac43b74c1780b6305a3ffc45f08d20eda017c02f16d51fa63ff880119ba1fa26f8c33315612c1e07b8b06873b103c0c4839c9447128c5114d73850e35ca6f7c4f30b2137b640383c51001305e65d8c17187537ae27484ed03f52236217888c9bd310bc45849e78072279a4bac28f12e937861508cdf0d4524862288de08f7b124449047b5853e31243d5ccc103f90ad615e82b5111105560aa842083031ed43d589a70f79042e2498181021520162398471100902ce00580090165351e14e81fc97b70a745ed4613885e184a6a2c25503fd2f2627882ee84db13c45e4420184da098c1004b0b96160432606c49303020432457c435115d29ce015806a94371a340e78c0c8de7351c6a28a1b02b6059c3794a1b9436058453949e7853a00cc01b89e6915f10bc4574de7895e04a26f2c4731a45378e14f80f5189209fa693c57f07a6349a6f0c455076d377e21a883e96630a1c5988d229b7710d4449425b89260abc12d4ccb88c60f025dec1fd0bc22ef23e6c283050e) (ReplayFast.packedGroup 6 0x27dc4c684e307271c4c011404988be11a417c802504a604dc4e48049125a307435a4383804a0d763a380d88093012426342ff8d221a2c6e642fb8a220ba62dc81af0771094e17c80250ffd08b6012821b85f211a4709418d87060f3206cc6910d1613cc06c413783660ee2077c02513bd03660c5859080ab0624077402380461d7a021cbbb122900960c68a010086009421682f90d1e117c346846500aa194c330865b00e623ec50981610e9e2642039c4f70a4d01562808043004a01bc02a88eb02c2260409b858b138626fc1c98751169a2e945cd89c70446256202ac055004a1a3c345807301b207c627b81f10c2103662c5802501b207de1f58a0481b3009402180d907d613f447d40d9804a04dc480850100de0fac17f8a0a80e701cc1f589b080e707dc1f6893880ab0094021816911d601540fb83ed11b5015647583eb11f5010e012818d00de00ac02184f703ee149c039813b0ca6015410d84df01b224e40af89350b162dc40c48945129224141c9802315dd086e037818d004a010c0fb84f70a4e01cc02a85010ca62664530815f13022dc44e183930ea22d345cd895904460bec4e340d987da009202ac9bd07da250a021c025031a010c4de83eb13f9010e012802b00de140402a89c500862e6c5f58960808701bc38f875507da252c02189b102be199c4c8858b16e228141c98a0a80ab015406c821b045a010c304422d804a01bc2808b9b0e3e1d5423282f908be10b406a84230cc21a3c139868d04f208943288519045a057c4d783930b1626aa116c3eb1301086e02a802b04362fac4a9815f12ad086e0158025043630a402183ed125d036602a802501b20fac1f7895912762d5438d421b97d6256206cc0250cc214040378b9b0e3a1ca41f589c71302177c107862480ab00ac5ef402580de009402a80d90a0e086c4d289ed0cc605a40af88f1131214842c58b7117e627944f48b89123d086e2838055031a26d40af8d4d0be2265209bc5d30d950366012818d0d1e1a2c06c89e313fa27fc27b866e81b327d450a84f700aa0094347868b01b219bc4d940d982d2057c06c8c2711c5036627b868f0d1617c433788fc80ab009402a8a1681731a3c34685210436192202ac9f500aa27d4305860880ab19d40c6806f0d1e1a3406c81ef026e136426584f304a6191c10d83fb184e1ad44de88f513ee263400e850f0e322bec0c482e9070e244a021c02b03de36840684025831a0be401285bb00aa10dc02189e30e220da2021c43700aa00942dd850b031a01bc305835d1392010c47a88fb09be19542978751169a0fc411688db16aa2372021c0251392063450080430a1601bc26f8b2b017110de02a80250b76142c0c6806f13ea182c32c89bd0dde13742978751169a08b44ac8437088223aa32cc60b0a1606340378659086e197426f8b550e9223ec05c8751169a1d8205cc5bb00de02e429747618a1611023a4c4df0b76142c32a83f10a5e1d445a688db088333cc1fd84408cbb063432c860b13fa0fc45aa89428cb3117c30a846505f210ac2204055804a16ec285818d05f201bc4e4865d13c6269432c84df02be14bc4c48751169a08b44ad874902d20154478474998520da232ec5071392009426f85bb0a1601bc4da865d02be05a42978751169a08b448084370be2254a38dc98102be2662388c02b1372137c285806f00e627ac32a852f0ea22d341f8822d127e31144ad46cb8d221a340d48d6a886f00ac1ae8b48804b00940c68a0113ea28444e4858b14121a443468437099616e40d4899502c2309c480443780de10dc35b8919070e01943888b4d045a2594365871b1a7a265238dc16117d62402365c6910d1e00ac3f286b59202173e0b08994886f005c011813b0312246205cc6150b9e182c36540258a0e00942de8314804b063405c84cb0a0e27d403780250d6a182c21b88d106ba353235ac18d00de173c468835d0d6a3532012c18d0172132c30a80250cfe1ad606c8609942a27241f8894c81b300d462040258ca60be40c680b90996141c4fa86150b2a1494285806f0d221a2c0fb860b1392253426f80250a5e1d4c3a88afb169a0ba4116837912ca162402f8a09070e246406c8d4c8be300ac1ae88348a0f063450040b98d221a3c05c84d6886f185436543158b16282205cc18d09e602e450485bd140102e60c684f70b9e13cc26c850b00de0c544fb89bf140a14bc3a88b4d07e208b4283894512be249405c8059135a0e8c1fd8cf311ed0c562a4818d062a13dc2e784d90a1601bc21b85f1087a226a2f8c68b11aa280450a85f116b5173e50084678caa285221bc4f709b20c540c6806f14021524285868d0a5e1d445a68759045a141c35a85df12c224ac02c84370c3a234c233835d032a23ec0a884fd82c2264221bc8cf19e60d7447d43158a16063403789e31372137c13d84f309ee27944f585bd0a92177c32a8b5a84f71a4434784d6831b06341ad84ed0b160c54293827b140a26fc1f589e484f706341ad84ed0a4e173c2ed876b0a7e144c21b84fd0a9209ec4e289b9138e13845d285df1909149e347868b0c1110de4e189e907d60fb450581f712910c560c684ed0d221a3c29a84d684f727d41f58a14831b13b429382f900de11a422f8315086e176c0c68b2507821a3438d80b10d1a09cc38d83c304f61a2c3d188371142)) (q (ReplayFast.packedGroup 6 0x1a2c135801d03f21842132c493161612d20b3c03304da0bdc27a86a281d311cc2488436809f048c088842a809b1b340434001809a27d4074894d00020fb2026c00102ce28041cc801d12f219f4038890102b226544cf8c3506fd00060b38a01073200744bc80010a86145c4ca815907d5000600089d902ce28041cc84eb17fe285c28580e9129a00744bc86910d1e27d41fe8301009a1c7426b82650a2e26540ac804f120200b45a48965041e2eba180c9f502ce2804275800113b20c945a78900809b143c1808995009a2c8c4b24167803a25e40b383ea80030e6400e897908d2117c232800107e228040ad8167132a24045b887691716148c5f984250a0e27421f8c0e9129a0e6428a8b85142a14841f889c88a431a4434784eb09ad0fae038890080030e6411883eb1402000456189f501d22e7c4a683ed87da27221f5c399003a25e41f58901164e056c4ca43eb803a059c4bc4399803a25e44da807102c62402074c01d12f203a44da816302ae1482074c01d12f21a4434780711202059c0ac8a01132a145c07484d7170a13ac50a89c906fe30d41f589f486ff2724504846908ae277c1cc832d06fe1fea290c90117d22652283c01d12f230d40388a0102ce2402281c2c50d6514061868cd089ff09d413381f889fb293c2a044e3911a223a26fc00d16f913762ea869c844f178411344db848a09621a1c2b1092211cc1a144d9895a2cca233c2bf08cd13261238b16898f12444dd435185760d42233c247187511060b48165143907260e4827e886f1af434b43ff86420ce451843cd81a2041a1d6c2b70edd0ea61578d7c8727388c2244387857a320a1c1cccf19990dee147897686bb29641d68a5686870a1c59c431595ee36ca17fc37b089d0bee40183c91c510be61938a3285d319c4488427d966e0b62129c2d31bcd08b6168862e844b15ec64f421b854a15f434e4217854a31da103cdb30e5e0fda0f7c2b103dd07f62be8c9e83ef0a9c08341f1827607fa0c6c295031907b62f981ec83df0a046de8dc283db0a1c571418d839e091c0fe4137839e091c15f822482070aec64140ef85621ef206cc73b15b211e205cc38707e2040a055c49f098901ce57588fe80df1294236406d8666356a034c781134d019e14986d915b234b447940658bde030c055405586be176c2a24043842e2f9a01ec4cb09a2163201cc2910aba11cc34b40258a9637142c44023890a01b200ec023003a00e427c8928804700742648c4a803b00741e1803d00462c7c03180b8804700f44ae8a010b9e010c012895d11da31640bc89b709da00741e1874700de1a44234845f0d1a036435b89cf121e138c1bf80230e2a1d5c02a85bb0b7e0bec4e940558d221a3c5d889d30a22135a021c025008623b40158069003a0f0c234845f040d010e00e83c30e8e0194033804301b223da021c04300e6015407789e50d1e1a44501851b09ae13dc0fb40ef803a0f0c1ae40738d221a3c4df89c309e6012628d84d6808700741e18747008603644df404380de13fc00e85c109be0154024852f0ea62bec374805707861d1c06c8042809300741e187470d1e194c03980ef0cc2196c5028a1305fe012428f856c81df1a44234827d08be115c4f289eb09e619546e989ec80cf019400e83c30e8e03644fb406580ca019a05cc81f034e382a033c067003a01bc348868f11ea23e4475851b09ae13dc47d80b9026e235c1f888db01de238c0c48b6f03de057c47341378b86136c3748afb0ea614bc28188e301df018c40f40b98caa198433188fd11e22b0c4734067803a01bc03288f511d6019c46b86e90e2a1bfc2df818c80cf00742ca83c30e8e299c705406580ae0e8a02ac34b1701007601e801d12ba280200ec01d007b00944ec401d803a277c1d48a10803b277c18a8067007a015448080b915f605a418a84db00de09ac13c8999003a008c03280ef121902e627f85bd0a921d6c0b0816903da25f201ec06700aa13fc18a85bd0a92136c037803d0ea61d4457d8759017207b40f888eb11f6008c1f888d7026e236a0f6c1ed163d07c605c8afb062a136c03781611302264401183f1121224d409bc18907fd02e6347868b03e100f618a84db00de14bc3298a810d2211a413e845f08ae04dc10d8661142e374c56180b91312058401e8720843723ec50981610172264209bc6531502119a033c05509fe0c542de84db004a01bc4db88ed026e019c57d875302c214bc4c1865301722a044eb406780de008c487818900ce2dbc4ea81ef07e224f209bc169133903be1bc81890132082c5b74055804a01544ec403d91e20d0c01e4055868e2e02024c6910d1637ba012c0ef004a0be4348846908be1a3412980490a221744174404984a62724024837f070200943a382f908d2117c06c813713ee24544c781890d6e057c5b784f7135607bc304404984a6272401287470092015417f89f709c601bc365898d0436299c1c9891280ab0124012874705f201bc02a88cd06ce00ac3a5822c80ab094c02486cb004a1d1c17f82f908d2117c2e1898f02c223dc60e83b88093012412980250e8e0be4234845f026e0e0c1e6805514ce24240b08c1d11ad015648d890302c2015446c43cd85f211a422f8d0a87070be4234845f122600c40c48b5f077101262dd82531392009417c806f08d2117c1c181370092) (q (ReplayFast.packedGroup 6 0x33d2136c40504d923ce704842b085a23c630a80ee8eaf05b416680f513261d5c3128c4f01ba2542351c0890d451d5e15180f502da0b1c3ab8993193e239e2c1860e91cb10d445e47ff8ffe023a471cd5f11ba18cc2d3850091bb15b432a85371c05236e1438df891b30ecc6bb4503990e2f5c28148d787ae023a0e8cce516b2074246ac7d30ff21fcc24884c707962ca459a4761891a03d414d868b197a264c2778571030e1a6437f81eb0c1d1d7668b8c0e8bff17fc66f85a30a6635841828b8700a20edc0fb83771981004600883128d97063c0fb46a3811a005227dc2a5059a03d40b687570d1602a405889510d46011404681b502ce07dc6c480350ec218042c184fa8d770b3c0e243ed8b060fb2355c21f024d177e2678bf88b6f11cc25c8af5193905a60b485b68b3f0254469456181561aaa2acc0710de5141624c82af0d9611f4143852f16620b6c2b085590e0a12f464b8cb50a0a177c2cf875d0d751d5e3478b188acf159c3ab86ba9007200c17a48d391d2323c58748c391d2230c58748d180020eca055c48307b610fc05548cf8d1e3622466c43f090d230e0598c8e913f10fc23d41d583aa02922a4ccd7053e073c1248c911b22152466080a51b2d07461bb8d6481db074457080ec91330a3402547478e8e1d12447c1cf12d5151e2488546911b119c70684c88b530f642d446278952189a41ac64f0c4d200e00683e88c4f1abc3138d4889770ac425d89ba8c5b02ec316466598d62bd41bf462d80be03b22d4cb750b52189c316856d0caa14dc2ee45c18e0a1ce43b982d90b8219946f2420d857a1a2407986e7097a083437e47ff8f1202743618d048ff71ce44bd4781812623a23bbc2a511be0bbc5e484f50d391dae216826c8c7f16bc31f45ed8cfe14dc2f684d68c5318cc31484d685bf0ac416f89ba84c7168413146578cae1a523b3c30306de0f3c6a84763894e03d41e7836f068a11b4176874f87ca32c2353c4a719ca045a136ccd513a1023e18186a90d4e165430a874e806f0a9c01b895504da07da045c08b011e00523b0c4e909ce1ad23afcdd506c60bac2d1475b9c3e049a01bc0371886323c35a426d84da1ad2321c3b308550ebe32183af165d13ae2d284ea875f0ebc2154631891a18c2387c3e501ba03245fe45cf88e6173c3874759895a161a33dc4a90b0d18c6254863082cf0a9c246816703ee00dc21482f709e21ad2180c67b0d3d09ae13583008d5716a4355862d18ea1c62386c0330e1910061b7848301ee12744a880b112ce10042da8e070836000423642f185e20bbc0048e008eab121426246bd8d7a13123a9c1cf18a91d4668982a702411d3e5ab8d5288bb120c22e47498ab633ea3a3c6c51ae5162618185888e870a545a9472f814a045a394caa3149a0574547423b87a21dda11bc23b046e21b2119c8770466224a393c05d0ecd1c862398c6d18c9197e158828706b211cc16c865f0cca31a46fe471f889212e42488493086a230a2c3c2c5053612242c3440187a2164a1fec40107fa29b2107ca8d041e29c238ec1cf1a8d1c6e01a8bf68d97156c3654719893a0f445ea471582ae29f2389c54b1b511c46277854d09ad1bfe5d1869e8ddf08fc4ba4383999a0e0c5658333148d02860508a8514ee056451746e982ae2a3a0adcaa3150a056c53b46cb88fa14ba355c5a91a2907b612281ec8c5710bc59c455581aa35da110c29b0e4d08766438bd70d550116110821d04fd001e0228075000d03060ea80c083af18ac0eb8228890f121c2aa46bd8942048235ac2a71bed1ace006800901d90efe28884ed077d1a8e06d89508d2f0c0c5df4691848209f232ec2490cb907e634781f885db122c176406d865601b200cc4e5003119be00e8d4e8ccf172c3b14425894e10922a4c00d0a91132615f84c88cc715cc5a542b3803a25e20cec2b30339198614d8cae84170a7c1054097965a025a32ec2c71b15196e2518c7c8cb32f244f346558b4635721cec18b073919260d38d308c8f0924680463f894a150c3574639894a18c614d82c50b0d17b60eb85ec8b0f161c599462f858a18ba13ec27d096d18963458dce8c172c242c94609987a327a2f8c43913950a16142847f01fd176e2178c0c8bab020458745d3893e33122e7caf51c35170e2448dbe86ff10d41bf45c188e612da0fbc48d03ed16fe24985bd8522012a2cec3a7176d09e636c8ad904f1164608481208aab1274472445d87b61312131c56904c61ac4228845d15fa099c2aa426384c609bc57e84550aa9162e5d08b2089d718fc275434589460c0c1a245899a360eec06a85950dbd161e1f586ae8afb123c1bf442587ca03742124549802600443da45438c7e18e426b452f850e323416d452786de0a9c246858715ce024c59e895515e11486248846f0d7a11e2287c3031c1102a60b68089015232ca285c36f1b31141e24f81de89d7129435544d1891a327c4c983f11b6911ee1ea8bc6840f11ec0628206896b16cc3a1445f8a2617a426b444b8d3e11442ce86ae886f134412481cf09a6132c4fc43f1854a37443278afd07db15c426b43eb8a32112c57e43998c6225a2024c54b00910dfe23784b684d7126413543018dae1dcc13c42ed85da023c1cd427991e633ec040855711d109ae15e86e7097a3414354809d0b2a259a104caa115aa082454641f984f2) (ReplayFast.packedGroup 6 0x239c57e426f86de0f4c1db425b887a0f4c25183030a7a1d7c3b342338dce12f46828d111969034625780d084571ebc6d987e083a31f5440083510ff9045654f8a8b02ba291a085c0f91b0103be1b783b7128212d2012c0251bcd038e1578dc0815b02b412f40dd89161d8a00cc6cd003103461ef82fb1591032e24986c6815b122c049836f0735023625283ae80bb023402e4025815a00942578b8c815b12bc09386bb004902361198885048221aa044c1b3045d0176119887c804b1ea406880250f320174044871702ce02b423781fd0f461e741e4808d1be502b6216848d1bfe357c2c18571179a0fb4314853506120da421388fb17d5022606880250f320174158846f1906022438b808d8b2a07f407a87a30b2e1e4c0b6895101620b3406e80e3036a189427d81db09a6054a044c79901a211bc012805d03fa12342578dff1abe0fb409382b10546129c47b808902222424083405d855212bc093879908de253c3a286c501de1854012899300ba336c3ab808d019624cc07280ad04ae08aa065c7eb1b921f72046c2b10466186416c82810fc501763cc846f01de0094387805d0f2e24cc1648cb1015a023447e405d8c321e92012c7a90f4e009402e8029979a0d0a012c0250922034440287f100ba1fbc1e284b90e762b6412d40258f521c5c02e8025179a0d0c3d34025804a029c02e80d1121a1fbc3f882e7086600a455c40a784921d4a014c0d100ba009448687f10fde0f1421988050fce00a41d686150b2a029c20a811103a2032c48040a78e1e129c6af82a312a2235446e88e3061a029c65880ad085633040468d5880bb12bc3d48127004a10f408a805d0f320ac43d38025087a042c143826f0e0e2b646f285ef049e1a02137c2d9047e1e52085c7990562124413787a680bb1e9c3cc802500ba0adc085405d8f4e1e64012805d056f0ac4248826f8c2a330a12dc7f708f21f7a085c43d021602241518909188e041a085c425094e0a8c08b842719aa042c137830b0d46041c03f8cc0822b039434b405d8e1e10f415181150222109c085805d0d46041c065856d014a0712014c7bd01de0adc3f34025804a034401442378eda2b4a085c453185900a62578805005224cc093402985521ea424884b70e8a1b143d28cdd0fce197c3f64025895e0aa4085844700520344402809d055208dc257810b088e0444012805d0e1e1a8c12d80cb08ad096e402809d055232c411b40298b1e1ea40148ad282170c0c012c0250546042c18842379c1e12dc39c873b0dce2b6411b825b1a0a1fe211bc7b90f8223fc3e14025923e08dc0128311895e11bc154858f0f520c44569812701ca1db421388f10fe908de01282a3021708dc046809d095e11bc154810b024e109c38780a50cc508de2578127094e0444387842308a6041c0658cb0804b0274257842d08de0094046810b046e0414093846f094e0d4c3a7842a86a71ea421686150816103407780a517f61c82085c0d50112042c3dc87c10f860d643e24237895e0094046890e804b11bc15184af004a041c093845308a204443d488f30f3100a63b6880f0a421f8a012c4af024e244c4a884af024e129c489835301a211bc21682a3081a1854215846307c60f941e68b13005200d401283d70a66385c29c8654804b11bc4f08557004a35441e184490e762b6411b8dd90f4d08de3fc87f30fee1f7c3f88491113108ce11b823286a70344237842d054612bc2bc8107024e114c22881110e1e10ac1a986638c2a10322bcc0c9019612bc6588126845f073c117440d8f5203bc70c87d281a312bc0688126841f16142b984d681a3083c0688915094e097c049848b01ea246c000857906de10341d3839a8af3246c00080d1091603d41b78408862309442c78ad315421db411987ea855310d43d2420f81a2245449984a704be024c24580f519ae0324481872f022e2c0c13782a912de3304188830b041e357c2bc82f509ae15cc6868662841f2f3423784af0f52111c53187bd19062a341078bc281a3097c4918915068a024c24580f508de2f343d480d1094e045c1548c830b2a3552491c915094e097c0498cd7019211bc481811705520d146aa8bcd0b2a320c3d4491f895e111a48dc345122b12bc48a81268e431fe43fb87f50fce1c843ef4915895e244c4a88d270389244e088812682d305a4394490f824e1c3c65848e18c062b9a1cdc39b11c20e7a22bc12f0546041c229850f121a243a1a9c2a3020e115c0fb80f503721cbc570812f06a627821fbc5f307ed15b606582a301ea01741848b5917de079c2b68192921f01c401d490d8546255432c41e7803a079a2bcc26f0af2071217ccabf00da0be4554435386a63512484c0cb03a123f607a81f70196264c5ac81eb0c49022604488fc83a3038c06e81d0919717641ef43cd88a60f941e6453b8a6a14ec26b472f859a1cba206c36f068a000423683e307ca2c4c1d085850ae6135c1868d550a32109a068c36f094e037408880d116260d140148bf5074200041e183a70b0a10342368d5500820f8c2ca8d89119611bc3b7400b80160342482c4cb0c21198e2a886629207038c0888ce516b225ba480c4a705460f046ab8377020e23f60468ce48ce71194339800091ef18cc1868bdd11ed23ee046802903ed23e61f686b491ef12bc319830d084e10b421e8c8307be))))) (q (q (q (ReplayFast.packedGroup 6 0x9404c859508921cfc360835d1c5a05543c84169846205a2024c4110091079e0fa81e6867712a441a4311885e15f2184c2bf0e850a8e012879e84fb0b1c21b42378946167205cc3850171089e5e78d6e8433339c2684217854e32a2109c3c50f3508461e483c51135059621e83030a7a0d8c18882f709e2059450c869b0e9613a2101c3c90f4507a623981e883af098c0eb41e9850e09f20ebc2a102fe337c229869d0aea33842a18c7a80ff01fc00a41d189261e14372873b12da32d46cf8d05096e18542ca80d5013a1daa0d8cc9f0ad215d424682171326128c0b385fe8307357c4858d870aea338422a85a3144505fe1508cdf0d3d05c626e867e816b156c6ec4007816a001a0afc843134e20620abc2a10c0e1a720aac55f0b8d0546144817e827f11cc46d41338d5604a201accc103ed00c609f8035006207da08ac4a318dd01265b28048811b17ec300865a80df00940df402b875e01ba012c025036e00aa02dc4a316060554704402b804a06f401540539a7213f2022c447094610141eb807d075a354c687892100b2118c3214043990632d415d87b6805700ac257802500a6010c0a682bf09462c7c022805502461b5427a80e5182e15e2022c14d048e0a8c0a684a3163e2f6410c842a8087014c012802b029a0afc2518b1f095e33dc14b82a908de010c02d81cf1a0e143c0228d550119011658d8c170cde01140728d3a811b00ac0128297095e33dc0a682bf039e341c2878053167e2c7c27a8dab0776048c70784690786350425b87430bd60cec39c873d0306324c1148c5f0d7e17bc30a880d102214ac334405b8b1e1e943b68aa504861e52021c053004a00ac0a682bf09462c7c2578cf7052e2f641238219042618442158d070232119428780430362332a029c0250056053415f8b3f163e12bc67b82970496014c46f864f08de016c038877705f60f7c0e8839d05f1016e251822680a700ac0a68025049618dc15f84a3163e12bc67b8673011a053431b8b3f09462c7c0eb8053087a0f946aa805b16362dec0a889050cfd02361258637057e33dc053874308ce048c0b7818309fe017c6604053829a18dc59f84a3163e075c21e83df07ca24841db83bb08c60ddc184404f895e111c068402b80560094171804f05c212bc67b813300a5015646f82e1193e1d84365405384060aa422b404f804a0b8c170802b095e33dc14b804f022a0aa418184a319ee05c402a8c2704060e8c02880531a1e2bb40468d3f085501565468aa102be055c5678a7d00aa2d8c1d18051077505c618184a319ee0dd4050817116c600740c58183031213b4626827f08be07841ad8d53077624842318643020e10920f0ca4b151a057455041158946009414b868d167e1abc35885030a6636840f08203022907860c1813116b904561548237151a2a840988714809f15140388374805712bc67b802505c20b8c251862f052e013c0388303087a3754108811506be14d429d840d0056352a08ac68502b6108427b81e91a0d013e2578cf7004a0b8417184a3052e013c46f811503c2089e21e821083c312bc17d83df084d045667b818b0306089c34e8c9f12161894006836b0245013e2578cf7004a0b8417184a30c5e0a5c050837502e2062c0c1804f060610f46ea853b189a16543d187930f521e9c24884c7057607842a3878d04be1e72027c025052e0b8417180a1095e33dc1ba84ed0312062c0b884a30a820efc207839b061a04541ef825f1aaa343402744f59266359c27a46298b2e040a308c0cf029e18420aacb0302a918462c787a50eda29aa11bc7a50b1e08da2f5c7bf0f6e0d443e245e590161f0c65b88128b7318cc292440d8606128c68784e915da10322c1c80d0792201a2a8c68b193e12342a84503967e140c1ba86ad014105c61ba8171014104ce34582970316060c113869d04fe04cc0978dca8af30a8c21542278d16062c0c18227186115b62208a4c867711a4235805f0675154637f83ec8a73152c28885cb0b71089e113869c8a670b1431f450f829a2cfc6b542038142080c0ad406f8d1a01ba27ec771074607fa27dcb1f0366016c03e44f5926634a4353408d894613a41dd83b915da10ac0468645081913a618187648183037c060439d8a2e15021b5cddb189d04560508115073a0bea0b2c36302ca0daa210c68308421a12213c42714f507a62f281e90c21109e2138a2902b22a0a213c16314f10e6e31984fc811f07840474165805a38420adc15b084e057c0b28a7486eb1ca40b48a2f02c22a12113c1e904fd08461818dd5042214d41f883ed08a61a7433682268423193c34186850c6e18cc31486031a0e0e6c108850e82e31c6c0c181e680570dd40b88d2f06be009c0158b1d1aa5115e54687151541109e3748a7e884b0444091414d960632ec643814d17ae34aa211c43310b9108627b8628881b15442dc42278d021a0c274822687cb2d94208861118a619fa113c4a30d0610845bb830d0a81075e31b86810d0613a430884d3044e32b40eb40e7828a039c5e043af88ca17ac13f43ad88d2354c000439b87c617ac1a9cd0709ad0cee06f8b5900890c5623a843306290cbe19d832f1465078614981e086870f241a841e18f0a07843c4431186c600b41b5430b894a3312184c74d0c850b6617784f50cb10ade2448de085470a9422983e30d3e) (ReplayFast.packedGroup 6 0x1dcc3be80830dce0b746cf8d05000e2b72136c5f504820b520bfcba702fd073608d878e82ff1ea43d187a70f321e742ad847d056214ba03dc91100f61932097c26302fe132c097405580aa07320abc63b174233840ab42658d1a0a8458384d9048e24442a986411742337c0ab84f3192504be2d2858a8113073c044829d025d060634482bb1c321c0430e8621030108ae124888e84370b0c19d407b813616842d5891105a203dc34685e10bd2086c13f817700f608aa12eccc1020d08c61508603121609246bf422b965a0e52114c2970112091c60c4219852e02241238c008427010c3cf41d18c62048a0e6c9930c0e327c07a82951436153c0b885cd0b1505be14e86031216193c2b8844a825f2b6436c8c3281131a3414e8b0702de0b2c0e780f71a0e04c40978ba101b62eac044839483630b340588951095603b20c0c1cd0ded0206040837d030103b60b681b51ae2017c23480ec82cb220c26387d0826b119c26484df00be2d9c6c640e784921c7206fc287056212441ac865f0b821c1c25e8ad90cae37f2060c3cb089101f631b82c701ea0a7c124827d039e357c0b280e7172e135c06f865d1af204d400a81fb02e6079a021c79d00fa010c06083c50406300c3cd40c180862c1403e80c108e21ea424884b90e761b644d3878d023237ec3cc40cb894e02c418683c0811b0a0c572825d016501f63c784af024e032c04684af00fa18bc2388203092612e439f86c10e762b64012804f008a31fc45d834110a1032e021830b011b084c10187a9057a084c012849308e212bc25c876f01961ce439d8595013a06c456c821903a2023409141d1895e084c238849309721ce40d881d08433133402780451599084e38b81bb0085084668f812280fb01f4091408d811a264a0e8c4bd12da185465a85950dce341404e8d9f01aa09b41b541b180fe0f7a0ccc2c716a5060e3b88d9c8303326c0fb4171891a327c01e817e82cb0924617415f825629920aac3c90e6d052e71084b281cb042c00a40b3934e02146ba407d891a18e2021c0430f3901be0728466808701bc238804302960f0c1e480c102f202cc17d880b0fae013c03487730efa1ec4373870300fa04643df40b38182052c1e1804308e201bc05987d900d2327450f87ad15b21f6c0e881190f6d02ce060817902960f0c021847100de055450f8813016637b403487730efa1ecc373870300fa04643e241558182010c15d87a709220a4464e85650ee603a425e842d11ae2f3203ec4930572043c08684b7013a035403e414b80de010c0a5414d886a21420a5c0c10f4e01a42db84930f1e034e08c878c818300943c840b3902632743e7407f86060daa03ec42d1b25016e4208c9d105d016611480c104ea01fa027c84f193a22e2022c55b0abe214a021c043179a010c109804500de013c02c8119193e339c2d3853109460c342dc814d0296176403e405982aa1ea4021806f009e0114224873b0db201642388e190c2a124402d80b281a30b8c05040b384561e3418a879480b70a6c3018183049a05c202cc06f02aa013c022802508921cec36c847102be0464673883110d218cc2248739097a0af413280cb196a035404e85950a01011602181f500de013c021815508e212bc02283c5004a37b43e48491096e1ce439d86d9134e1ebc08c8c9f0f76111c05940458086011464f84af088e232c5644045808612bc223806f02aa010c022802501321a2c23884af13e22b2452c812304620b0c70c82bb190618542ca80591266305453182370332114c02d8a8c80b30eac2128ce2808b112439c806f009e010c0aa84af00b2046464f844702ce2ae402288690167128c1b5897f061a0f8c6704059808612bc012835b0132111c52c404f80860554238804f1c5601641a1842280b310cc450404f80860844027804302aa12bc224873b0db200941ef80d113ba02cc238809900b2295c1b18351046102ce251868b091a327c4c9803d0bf61c4410c840915ad016604c835b14ad013e02181f50086013a022c2e71181010e021804507ae0592022c043087a0c0c2518dd500de055414d868b016600943d4805901ea0112059c06f02aa046401287a900b3080c248847109721cec36c805906a2057a02cc47109721cec36c8362808b347c2468c9f132600f410c87110e2611b40598b5f0799010e0aa835d07ae01140698043096210b44728ddf0b120af43ff404381a60d741eb8303094605543458471004a383c25b87390e7612f436c81b100860dac2ca87b70302343c6a9892100fa386407a846300b223620d8c1550f51034e1ae815500de0aa4012811901ee0f5c18184a30d1611c43d48491096e1cec36c815f0576386464186150b2a0d7a022c35d060605542388377008a1c7c4728ddf06d61ce2022c35d06ee0f5c03789dd053612bc5648123091a327c4c981b10ad2336c06985cd00890dde1eb806f0606128c0aa8471095e0464012809914ae08c41ad82bb123a1dbc30a85951a1e354c2128bdc86d712f437384a319a6367c4b684630aa90d8e3d889a70f950d7e6878d531242118c088864286bb00940e0435b8f8e1eb2118c7b3010a1f3a0fac433086a22720aac15500de18e4246873282ab01bc31c848d094a0b143578b330c5e287c01281f5040605520fac1f5086a21920fac435105622dc1bd885082ab)) (q (ReplayFast.packedGroup 6 0x29c188879e82fb05f44318b150e161c0c18882d30546070a0bec797120e08e414382d31b621c1425e87a9092a0a8c0df417b8916129c1b78cb10d9e0ee4187808a82e3177c1f4412f825e04e609c832f010904e61948335066e28da097ca49148501ee09782a1013604e42d2807a82cf091c0e78deb0a7e35a428984c882af0a3c65c414988da106c2c9411788a2045a0a3cb9702e100c6153848d194600c209cc4eb03ad04be131812f16e619040ab40e7993e13544c940bb8dc62832022c083008a297205cc623110901ce1498291102d019e2cb8066807b0f841fb403b856201cc6404007800e00ec0de803c81671c9c1de403d80761e8400381bb0f3a047c3c880b3132e155c3c9816b007a1e32033c8650c2e218201dc007007606e403340a9847208fc43540678f3a019c3cc40898bf2081a033c7a1000e00ec3c98089017602a41588c890f4e1e3c23e8287162a2cc429787070db22b641ec811b0f1a11e414280b900ce1e541f78ab5159210fc16c40a9991202a408482b119121e9c23e8973162a2cc438287070bde233424386e7097a1cac3cd842d0876367c4b682e708f21e7c5a3840307ea1e5406180e6817702242d487a88113022409c847d056202ea09ccc890f4d02a6282886681131e4c644813901520ab43d487a50f1e0734488809b0f1a136c30a859504da1c1438387950dea1bec044819d0f2d04e63d3847d055e02ee0f687a4815322fc483884080b308e4443403b8f42001c0df879d0f321e44054879100b200ec05d82b105fa1e34377879481770bf464f89930aae17bc15882830f2a0b5c14187070de21be411f812b02f501663c880590153174c05487a881671e3403487a681530ac46be870715b232743d340598f220164242803b01521644158868b016620fc41580f712ea1d0411c82a1110a2bf40cc8ba9126502ce04180990d16048448b82cd048a295412a82571266073c1508bb48153016464f85690936121430485d9098a10e40b3807107061e6a02cc5d30f3e016442a8851056232043c580a18d8a136a02cc79f00760ac46be8705097a32043d2403b8ba61ea201ac6150cd5001e3d08007006a1e8c3ce803b023e0bf401185ef132e155c242878d0f2a053c23f889f180a051c3cd86dd0db60b9c391872d071211341fc403b8f3a00ec0db8023132e13bc2ab86a10536121402c859508220fac08e87a90f4a1e3c65a86df0f0e035436080a10be2183c2338b46814314a43cd40598d421ea401d81b7023a12744cb85570536121434582e1030e062c6b686ff07da01641ea8d611a9613ec0684059828e1e4c3c78499138100f614780b280771e8c4cb802309de16342a7854b0d420a6c34580a105fa00ec08f80cf007a212c42f88ab104621c40b5859705761a24078828f1b66031436b894705c2072201ec2fd019e1a8404c8083007a210c42a8817108a165c0628a50807b0bf44cb8557090a227c0a3878d06f6215c1c5885c80771e74050811f05fa1a843c8803b105a05f443d403b8142047c041809905fa008c4cb84ef027216342a7854d0a9600f42ab84850076227c08e8837028e20541c588328077033c160849d113e0e440388bc9007602a44d386d70dce367c68280d5013a0f040da8d711c4e1da4031824b00b102a640d88210a5a04ac52940a18f3a1a843d48997007a008c277858d0a9e047c04c80a103ba1982050c0830046265c27786a101421e5c29f80a90a56296a054c68b10ee35b418440a1810608146db87a50c32297a01ac1c7006a1e72042cab3158e0cc4522404184ae066412a4035800e12140428035113e0714152803502ce12141f882fd01ea2bf434f868b02da01c43cd82430b6a130c020851f0a2a0eac3418c5b049d00d60e280f5054a121457e85710d3e1a2c01a818f03ee10a41ea817f19be07ac56f81ad0356358201ac11b054a121457e85710d3e063c0c581f700e210a424e80a9006a05fc26180ba806b07dc66f803503e605240504147878e1e6a05dc16d01ea0a9457e85710d3e13bc66d860f042e15445a182c7074a2d5c128805d0f3e03ac11b40858362001c0e2812101ee12146e883f1054a2bf42b8869f09de05b41668625031e062c13e812105fa033c2428afd0d3e13bc05d86bd060210fc0388243010a222c11f886e81770b3425084c3017614ec0ea83471b42076c31a81470d06149410a85c883ab0b3401d83690a36147c2918683036a075412740bb859a01c44a8803b0176089a13ec89f05dd090e1c18677130e01020d8c1b1038908de55083fd154d06c6003812101ee0a942428afd030e1a7c277868b059a1bfc1f681b1046e1af417782f717a210e43598950846f048416680f7030e130c6c4895101620f546338237036a090c17941b1800e0a942428afd030e048407b868b059a1bfc34f818f09de09f40bf81991b1202c432d81b084fb001c152848515fa061c09080f70d160b3437f83ed0d3e15c434c818f09de130c6c489510162319c05d8237036a089c121c1470d6505fe12b80850e8218341218892810b2a5452a8381153d001e3d0800702fd020e3c680850f21001e3ce87a301061e9c08f827d000e1e3213ec78d0ab61d243d487730ef60e3437386c10b2a09f43d2852b0b8909f61cc862f0f2e28343cf4083823a1e3a003c4990ab60a4c3a486e1140e) (q (ReplayFast.packedGroup 6 0x25440418119053e27d416680f717da09d40e7862d00822f840f04083895e04a40db809914b2020c3ce401983ba00f458281dd007a01cc04a811907f60a7c07e8379059a03dc25781c702f205b446f809304be110c45781e713ea298c52c8a7d03262fb40208075004216145c18aa1010e0064569409583ba00f404a8950813f073c14a81a5026d025603983fb01ee077401e84af088622bc089809513ea2b84257812917960c240d1850b033d025603983fb115e12bc221810903ba00f43258b2d0d6606540948295036e0b8c04a80e900be027a074cc491b4901ce0ee803d01d206ec109879f03ba00f4058893303ba00f40398b0508de12bc0a48345088e01c42a28ac914961fa4567407383ba00f4058810d01d2046415183c30292112439d8ad900e505261a281f480e71e9c3d2807318d504360ee803d021a02c4244868b094e077401e82cd01ee33a41b78148821b077401e84a7059a03dc0868ce909121a2c1b783a71af611b42da85b107c60adc2c084d6821b0774058803c813f298c52c8ad5151a082403a80470a1a027c0a140e983ba00f4257879f008604a4166870f19ae02946cb86a6814f133c2658650807b019405380e9021a00f2098c48f115610bc0aa8854821b04c4126878f02f60afc0e7810c826333ac0bd403d81d2029c032817d007a091c15f81cf0f1e04360988c5f0f5100f60748a1f0079015625b8e1b182625ec453403d80ca029c074817d00aa00f43c9404f809e2292061c4b708e61e9a01ec247039e0a5424783fb115e0c4439c873b0dce1cac3c782b9021a1e943d3846f01aa00f423380c317790156257867b00aa048a0bfc4af03a105f6053806502f71e3c0bd86e7026105ee506879682df11c405b414d895e2244424889508e600e43be870309c612da077c87f092e22aa053c79f029a03a43c9806501de029a0b2c56b0d9d03be02187930572124c50f84a308de041425b873904661ea2053c0ef0572029c082c42d0086124c3d48bcd068a0f3c3ff40a788de03bc2578123020a010c2458cf7004a0ae42498cef096e303404e873901aa0d1425e80010bca029c3c887a902d60a441068164820b010c0bf82a908de010c0bf868b095e048c2458cf701de009415c8493181a33bc25b80d50e72029c25e87a9196e38640b28619101103be02184a50b0e18bc1718043095e048c2458cf7094a1a3401284930f4e11cc1b7846d07c603bc0fa84b70e762b643c880391c2a17cc40440ef894a1a34245836f02160d143b38303079e16cc2d784b501de04140458d9500a237d20adcc3f09ad0536032878e82970f4c6074141850e11cc3094133839e317c098c739062103c66418cff19dd029e04e8295057e073c1848467026e029c31e84191af62d942a987e481d31c5c032c79300ca1e5203dc803071d01a639d831080cb03a4034807b02321e3407882650452086403287a681e300942578b0d0f2e03c4457844302822a32078c4ad05a209340ef8627149e04c40ad404b8096212a074c069120e0702069c79d0f1a0dec3c840c186c6229203dc07b0f3102de218817a80d301a403d80d30f31029e234837280df125443e406980f601bc02184750f52029c034879f0f3210bc70c86230c2e1e5c3d281bd046101a605387990f3a1e9c03481bd0f21029e23a87a306a2023e101879c80df01ec037808f0f5211d415d80a7016e12240608c831c32165c0748617109e238445b40e98546232205bc2bb092211d43cf842f1906386425b85970c2e188c39d8891052a22e445b822b1105029e15d8475014e122405b80c19b0e22ba047c08f0f520aec23a80b70912361c154408f8f521e9c15d8475011e02de64185970f45023e15d8491085a2f341e7808e80df05bc03d806f016e030442a81bd112d030615d85bb06f211d43cf80c1052610bc49b8c831c3203a439d85990b36187409940c1912a06f442940b78f5205bc053c79f0f4e10bc15d868902d60a3c23a80f1126e320c70c80e90e721cec3a285990c46158c37e86d9030202dc07f406f80f600940b780a70ca603040a6885508ea124470c8cdd0c2a01bc149866480df231c03788c48183029c0b787a9051e124433287a6814f1ea43d2802502de0de4053825b0182214c4238293057612442dd8475179a320c70c84b701d216642cd861f0e7604ce56c869509c2159a060c0a70f2e12ac248825b02d60a3c15d868908ea03c45e68c831c3212dc2ca873917661bd437e809d0335028621980c0811b052c2e3407b8f261e5409982ad011a094c03d817d004a149c3cf879d091e1e941018ca501421d120bec2d3055a070c03dc07b044a010c3cf88af0f4a1ea43ce861708e21ef20bdc6170f7905be1508d12804f009c5b54133811a0ab409982a3004a123c45787a50f4e09140f441338f9a094c04682ad0f4a1e9c23982d305b604cc385879f0e06386a099c0430e1e335c0218cb103860f4c67885cd02f502363c9817d011a16ec099879511c21e74101847106a21ea4168816e826705f404682d3095e04cc3d4879109220b7a0bec08d0f261e9c1568473162a389438587910e060c44151408d82fa1e8c3d387951a3e34740bf890b0f1a1e443ce8557011905fe2448d8682fb05fc0be41878e060c420bfcd3502fe215c43480a70f3e1d1c188417f8f2a05fc4b8874482ff) (ReplayFast.packedGroup 6 0x162044c3e10111025614084ba80ab218441288ad00aa213200bc42f002d023e0478006811b010c4514087885a04e2041ccc70ac101fe2378006807b077401e40198516006203ec07f0ee5006623780c50926006425b40738abe0f24046406f891e10c4348405f86de045202dc0d9062101660e582611419015623b8cd902ad014e2778114809f0af405b404b809615b4517404b809636b453b404b82c6110453f401788de0c441f08bd2800b00142578127002e07740db803c808f228c4588c9d1099011664187bd19de2ba46064017802e077401e81bb00b10076257875a802f0014022801d002e017c0278047107a05044484047800a011400e8017009e017c247846f0086011c0a682af050e3894025404f80be123c23788b91082214c44a88a905060abc1e48b3a802f011400e8005002e229441e884f1172124c04785b6802f077401e8b05002e011400e800500be123c023804f03ba00f4160824d0262125c099848f01de16f4423404f891e077401e82c1115201543fd4047907221042de882e803b001438b8017008a011c027805300b61e7c66b800503ba00f403781dd007a0b04126829f01ea00140e78ceb172e19740c6801d111a05cc30a87b516d203545bc87a880df11cc5a38b05056a176a02dc79f03ba00f4160849300aa1ce46f480c280ab09343738a0d110e073c6758c5f117d014e023804f19ae011400b81dd007a18bc03e87a3056a1e9c08284730926122c0618cef0e721cec04e8ad91b2e00e442a836f09460dac1a2830f00020392027c0050f1d011e2578005024501160028017095e084200bc005008a010c029846f00be123c02a873b0e8a2b64362805b002e053402783a910a602d44254017808a014c237800500be015439d8ad90e721b9c02d8a0d00de073c0ee803d058e123c1238c5f002e160c0514017808a014c237800500be015439d8ad90e721b9c02d8a0d00de091c00b829f01ea073c398804303ba00f450d8173008e2ef430a8cc116d203542034017800a12bc0928053008a11bc002805f00aa1cec56c805b0e721b9c506806f039e0a54123801680df21fc4238c9d110d016e02d883880bf010c41d88a3115a21342df88b080ab123c021805480a7014c02cc0050e2d014e022800503ba00f42578053039e0b04150812319ee051a029c1dd007a084c5828082808f073c14a8134808b077401e8b05000a12bc093800503ba00f42578295008a110c4578047039e091c4f889f502ce027c0d284df17d60dd2023c04501061e7a022c00503ba00f42578021088e07d4010807100020dbc251812305c6122c66b8aa102162f3c6cb8015199206a40434021868a06bc3b3401d839e066400e81fa803336bc39d4005800a077401e82cd01ee12bc01080b112a200642d581bb037216b4094829f08de1e4402281cf049236445cb820b0cba363c3d54045853e010c5968097008a0f0c1dd8bf100c20972022c043012a1e7a00cc4ab03ba00f44a880b10042010c00282cd01ee12bc022816d053a191c0db82cf01da2fbc3cf8129011e16d46c4848f0c0a23e423784b90e721d1425e86c5003101160ee803d0042010c04780470f3e123c0228119029a1e9c09f8b0501450116237808f00861e7c24784b90e761b6426680990f3a0114060404783ba00f400284af00e6180c15084ab12a202c416680f702520934582890b1b0e01bc052805308aa074c02f8d7109ce362200cc01904b20164143813f008e0b6a052c6030149028e0518854814b099c13a8c790d6a369c0378116814722ac2db88be812b123c25c87450d8a1ce425e8019124e37ec444402183ba00f4684802080eb114c645402183ba00f458281dd007a00140108075059a03dc257805280eb073c16680f7053e15245cb865c80a709240e7864702520a545cb865d00de07ec00e809e809b19dc0ff402186f200140ee803d059a03dc029824d012a03f466b81c702f205b4049825f019207cc0f280a5056624b448c8a1500ea0084272804d025902560028053049a379a029c1dd007a0b3407b8053053e046466b809502da024c12f8bef03ce03244f08227041d025602980738232071a029c1dd007a12bc02981b70251017e342867f082e029c359809480a7077401e80b103ba00f44a884af02520a540ee803d059a044c039805300de09d46cd40538226077401e82cd00a6017c2578129052a03dc0d181a917de362427680d0812b03340f840879496057454640738226017c0ee803d000a01cc1668d9b0bfa18140ba85151aa901ce00285fd0c0a07746c4803c80bf077401e80b103ba00f44a884af02520a5400281dd007a0b3402f86850cfe105c11186b31b4a09d40e98d190369017e089807300be2be40a9851d1aa901ce00285fd0c0a044c0ee803d059a01cc066813b09fe36240da40738bfa181416686b306de36246cd80cb02e901be6d18da4808f0aac444401980de225a00bc78d12d61e9a002c4af03ba00f400c81bb02520a7c2d5807307f603dc0ca8443115e27d40418205039e06640d281730342068c5468a6315a2011c28481430dd61bb436986d112a203f408481dd01c2036c660801714d2031c00280a281070fec3258083095e110c4578ad48107186c05c88bc8033077401e80b10031010666b8de28033006403983fb03ba00f42578443115e)))) (q (q (ReplayFast.packedGroup 6 0xac2ee40559c3e1d42015c5310a6e00a42e18d130bf6099c0ad40298052170c003400587b20012014c5fb0c02168a002c0050052001c02a8225005501560038e1f1815005e241836f002d014e24e843b0ea9013e2c282eb16d9012e53d8a8903c62882024c0a9046a21b2021c04305f201b41ff4047861e0c1c222404588260cf4681404385f2010c1968317147d010e51b8323155900860108006807b0dbc1e8849d047601241de403587a2120c3ae88e88063003c584823a805f06dc0dd8bcb034e06dc018802f08d609a422c82770036155c01a800903060d844cd83a1000d00d63a58034805f09a407a8277005d00e61e88006806306bc0dd81a7036e11ac07a846108b203dc018807102460f5467e847a80632f2c018403586c230ac138403186c231741384005800a22ca015c005104d00a600288b4804b00143d04021887624c2003c005000d00761d88408803304bc0438019010a0cb455b4019867237c200bc49d08d9002e2f183e8800b0014051801d0016371c3d3400b802e0a6c00c842f0546377400580cf0f22053c0af40198032124400e8475096e1cec36c8db2803b002c3c640179bce002e01280290f3e04643c780170f4e002c3d480a30a4211e403e8bcc802f007401280290f3e04643c7804300161ea42488017044211bc010830d179a0dac3924029804a00ac00e80a300521e4400b802500161ea424b87970256092c15e8299000a11bc02d842f0f4e01142468031028a264c53e8d830cee012a015c1190f1d00a601281b7002d009600587a90f320ac401587a708e600a415187911c4a00943d1402b80161ea43cc82b1092200a4151879f0f22010c11287a31afa1c1438584bd0e061aa405085950ece1e6a014c79900161ea405182b1050200a200ec01d00161ea43d280a30f4e12441468664803b028c01a800b004a00ac08c8e1f0f1e1ea415e801c804b005c2d680f50f3e010c2518cf1015e0092015c02b003100d60ee80190072046401e879f05521e3c021846f070e0af46778c0d0b2a1ef404e80d50c2a00d201ec7a50f1e11bc02740398032077424680f51326327c277802b05461e7c02f80e6805700f43cc402988de12443154017802e1e4a012c26f07a6122c1b783ad02160c34236808b07c6059200bc02b0052006400b80650f1a0a2c70e81dd029e03fc6e380250dae1e9c3cf84bd0086131c70f87a28057379c014c02b002e019401c828d08e60064248879909761e8c02380df0f3e1e946928028808f005c032805b007100f60f787a48073005c08c803d00721e7c02182250f4d00f600c82bb0922005c03280390f4e08943cc828100fe18aa01cc0190922005c0328799012a1e8a015c119002d00960158db2802f005c3c7401d8f4a05bc3ce4017802e009401c8019003a1e7c15e846f01e20aa412d8bcc803b001400e403980861e7c01e801d8f2a016c3d34017802e00740124017808600e401e879f0f2a005c3c64039804a01fc00c82bd00861e7c344803d092603cc3ce87930f2a0c4421783e103fa327c081873b19de113c3c88557032e1bc4395808102a10096012878e806b03d4244868b06de128c3b38501199211b408580371316088404580531a1900963c98019004a1e8c2378493057226ec3c486c3021e0d4431483c3085a02743cf85891799009600c87a3092626ec0c3878880331ea4005c0050f2a002c0124017885e0062005c035120e005c01c800b08e61e443d18e25055a2c143c940398546016c00bc035043e1e9a005c00b002e08b401a400b801600d43cf821f00b61fda015c6d900d1005e00584af025200d410f80170f4e016c15140178f4a00ac65f877f0d8a005c1208258802f00ac65f80250b9e1e7c0218773006a0a3434381dd00161a342578849083a037459f80171b76111c128805d134100d60058716805700ac00588951176090412c87070e162b64381803510ce1074021807f1c36011a01ac00b112a22ec12082590e0e2b640158281004a0ab401a804300fe01bc02340358016225445d824104b21c2435f82d10d1a00e43cf80dd192a07d401a40398016225445d824104b21c2c381846f1c3500ae42088bb0016225407184930e161c0c1bf40258016379a00bc85b013221f2005cb05001618c400b80650e65005e00b800b00561d6410f846f09b216540128a1f0c5e086c4118829104a205c247842f00e5005e005802b0eb2087c23784d90b2a009450f84af0086023c41188291056209422188af091e0f842fb801713de27cc17f8392805705fc00540258016287c07e8025171e1d6410d8096804b002c5c7875901fa287c0128043011a0a8c02a402583ba03f406784af07f622bc22180c514d1002e005803d0f4e00943cf805b0f29002e0058119001601943d38dc70f19002e0058ceb0c5e001450f80a50056211443c883310ea21cc03c886a805703ac65585950056210402d883a805700ac3c8828d0d0e0ae450f816b00b215746538038814b218c418886710b221844218079817600e202cc8ad00b2220a015c2b910a622c4443816b0512035c4b18058801732ac16287330532002c00280a50f29002e07a85af095200143468b3f00860dbc245810b005601e40bb800b020d02963cf87a70b9e1e92051c0050f29027e0078bb8813305ac63140978f26034c3d1405981e6) (ReplayFast.packedGroup 6 0x4c010856f132614e40508120804300440038003014a022c0408013009e063c333401386de020c059809e8023020404580030022010c3b4816900610046003801100ae014404e401181022ee4001800700ca2fd2004c07300c1001604a8a4c8007001c02980010102000c035802d0071000e0408c370066002417480030142017c29c8092800701f404580090f3e00ec0408c3700662e54207802b000619c433b806700a6000421680050a62008400985d70021004e024807b0c46004a008c39f00ea0dc42f64009810201f40008b95186e00cc090803704be027c333809280030224045808105e202340048c8f00020042046c08b01020bc403283131612134c265809b10062342044ccf900fb022c007406d811e0224036403f807e2f8c03584151c0e028c17884cb01360bd400689ac80e7029c03980951589018655a807d159500fe35c8043082a028c01f80070222026a01fc04316fe02f420a8e0709961da41a68061088a137c01f813d000e005c046898511de056453d408d811a23d404a88ea811b01bc04b89bc80c3010c5bf80bd082a381c265841f069a01842228b670cfe07e400b800680d7023403580a9010e2932046cacb1582023452340a9810a01aa053cab5155e021455d407d80fa2b02052c06500f2303a008c093002e00cc17a84cf099600441f4406b958a01bc520403d84ae08bc12a403980d60272012c039007a00e40128a3500e628f2012c039010e025c555401d803a0092014c0290049005e00b8024806b00d401240a18802009204fc7190049027611d80248047008c012409b92ce0092049c8e90049023e24d8024811710ec012408988720092041c49d0049020621f802480ff0474012407987a20092036c4c50049019e260802480cb120c012405f804a1c644b387270876151202ac02507a212742c981af0e31014e2618024809f2c3c012404d823e009201ec08f01020194518403b8236009201cc039156228cc0458aa8807300e4050807f157900e651d8079148500c601c8031012e02545154039952228a404c8a9a8063289c0378a92805719f40264013953a28b40438a96801f00940038483023e00c444f8039023a004c052823b12ce2c24004800f11a5004e003811f0062120c44f8039002600ac2ab80530376177c00083e90036005a009c013001a167a018c03b0f4a1e7c01c8007126210b408e811f0f1a00c43d38055038100e6003811d023e02a401c403b807a001c4988445093a04740dd8b0500760f441b782e30c9206bc053805d0e3100f60038931088a127411d834b06920b8c3248374807300ec24f868d000e120c09082c5071a141c14b85190072117421c803d06de11b402785e7041d013e1ed849f0d1a120c2368c071812179c17580bf06a500f62358007093e11741ed848305c622041a78c0703120d5c1aa8190807300ec090838d0a0e1464352849f000e120c01c85570ae616141b7801b0ee900ee003803d07b600ec1b78931036e048407a825f01260bb40278b0113461c6411d88cf00bd00f601d800707a202b45e2403b8f52001c46f848312620f4401d80ad00da1e3c033809d12ce00f45b288e9181e024417a4067800e31c468285970dca219c13c8818807710b43d48007087e10e43cf8083013a00ec41e8d63116d00ee0038067107e210401d80310e69019e638806718e5020e1e8849d0906164c01e833d181d01b6003883d117209ac41440398f52127c0038483004201b459f8039088a1312036c00700da1e04090406d80da0b8c0de80210a8a1ea424f821d00e2001c379818911d101b658287a880431ea40368025160a008203dc81d110e02244354021800e02ac1cc8483004216a449883d1015a0484162838d0a0e189c6438071067e19d44a081890de50086003807b058a047c1c6849f0156120c010862707a2250456d800f0c1501ee0e18083000d01b63d48025000e01b416880f700421a34241862707a2005c62b8941181202fc0c2406d804a0b4462b8007013602ac24180210236189c1e8802b1282293c278800f013e2c24021405d86960d243794053804a001c1e88007015e088426980251ada0a6c011899700da122446f823d1a421a2c02980b5087e0c0433b855900e2017425f807a816b001c058c931004902be003800511be071a02fcbcf002e017c38c40a9815200941ec849d023e06f40dd811d07ba0dbc05785cd0e3219e419e8b0e815f120c01a8c61067a08ea054c02507b2047c0de81bb000e01c41b782e3014e02bc05885cd015223a2058c02507b20dbc0538719163e1bca057c48307b2175c2e88035183e00aa054cd85001e1e0c37940a79336301c00f8afe814b2b6c46140a38a36381a050c3310f350266199879a812f0cb43cd409586561e6a047c3370f350236193879a81170c943cd408786461e6a042c3210f35020618f879a80ff0c743cd407d86361e6a03cc3190f3501ce18b879a80df0ce43cd406d85fa0092034c27b17b50196194879a80430084012405f87ce362200ec4c10039017629185170085006600c836d0f35002e1d9801d0015016e2788b5080b315dc2b5827b1bad010e1b380430f3500c624082930be631ac1f087790efa1cb416e83f302020b942ea402b87a200d45f2803112cd00a6229845a800b00a434985bb000900a600380290af6)) (q (ReplayFast.packedGroup 4 0xc1402e82e31796308412a82570ad634241638a250d1e04840d080770081003e032836f00f2002c0588001008e00340528bf5031e00140418445130e15641868059179500360008b9f067a0114222803f081e10242ac827305c600f2005c00b163e018c03c80830c92207c0d38c1e801702740d9809e8013001c03f804d0022002c0068051004e2d842da8008801b002c1da8011072e010c28885cb001a00045ce400d86ca0092005c01106de019403f804d0106027c33c81bb005e063c5b5800d001e139c53783b3001600a2007c06500220e5c04f804d00fe020c1b78679037600bc0c7802716d6003400c800b075a003a005c01d0766002c011817080230dbc03f804d010600d40db867900fe013401a81b716c201441da80a50162000400883550a222e62008c00f00ca01b40354009858201fc14b80911682083c0ec8bce800b029400f804e800700041f184448003014c001867d0102022c00080090ed201c4002801100de02640b08a868023004452340058002000c33e8abb000619f40408071000a000c33e805315950026001867d0002020402980088027004c043806f1399004e47a808511d9000604080030cfa014c038800100d5004604a8010800b025c0024011947201bc55d400380a6001c001807d0102022c0088677014a) (q (ReplayFast.packedGroup 3 0x3044007805b09e2103c379804b0026005c00185a31b122d12008c0b100020014222800d013a002c03c836f010601945f280a50066306c0048c39081e1c3401f86f30096095c00980170216102c658803d175a0802007c09d00f201945fa8c1b00850016006809f00f2019402a800f0022001427c86c90d6e2f92008c055013e02740588001001601e40328011038a01fc0048d4b17ca30443794011813e027400580650b9a17443678c1b0de5003e058800100ca0b8c12a8257037e07140e78d270afe169c09086cf02960b240c282eb0d1e01a2006c0b10002002c03c836f01060194023800d014a2fd4002818f001e) (ReplayFast.packedGroup 1 0xe01e403280b10002000c07b80fb01ea03e400d855717ca02940198015008e02740048120800702c4000800b00f2003404f80050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18983 : (runProg 6 (evenMask 217) (s18983,get4 s18983 0) p18983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u20 := (R (R (R (R (R Z4735 u8 8) u12 12) u72 72) u76 76) u84 84)
  have u42 := (R (R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76) u106 106)
  have good : Claims4 f s18983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4867 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1358,(R (R Z6672 u64 64) u128 128),Z1358,Z1358⟩,Z2199,Z2983⟩,⟨⟨Z247,(R (R Z4996 u12 12) u76 76),Z247,Z247⟩,⟨(R u29 Z1501 29),(R (R Z7565 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2339 45),(R Z3101 u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z6028 u64 64) u128 128),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1789 u33 33),(R u49 Z2578 49),Z3596⟩,⟨⟨(R Z1121 u24 24),Z6412,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1937,Z2777,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4911 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1403,Z6810,Z1403,Z1403⟩,Z2236,Z3016⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5020 u12 12) u76 76),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1533 93),(R (R Z7717 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2412 109),(R Z3208 u128 128)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6146,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,Z1824,(R u113 Z2616 113),Z3651⟩,⟨⟨(R u88 Z1177 88),Z6505,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z1975,Z2815,(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4935 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1426,(R (R Z6855 u64 64) u128 128),Z1426,Z1426⟩,(R (R Z2290 u76 76) u106 106),Z3043⟩,⟨⟨Z455,Z5225,Z455,Z455⟩,⟨(R u93 Z1581 93),(R (R Z7775 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u80 Z2474 80),Z3335⟩,⟨⟨(R u20 Z941 20),Z6210,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1848,(R Z2677 u84 84),Z3762⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z6554,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,(R u103 Z2029 103),Z2846,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4973 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1483 29),(R (R Z7127 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2321 109),Z3066⟩,⟨⟨Z555,Z5978,Z555,Z555⟩,(R u88 (R u80 Z1640 80) 88),(R u49 Z2527 49),Z3458⟩,⟨⟨(R u20 Z999 20),Z6284,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1864,Z2751,Z3826⟩,⟨⟨Z1327,Z6630,Z1327,Z1327⟩,(R u45 (R u42 Z2084 42) 45),(R u113 Z2921 113),(R (R Z4828 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4898 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1369,(R (R Z6688 u64 64) u128 128),Z1369,Z1369⟩,Z2217,(R Z2993 u106 106)⟩,⟨⟨Z281,(R (R Z5001 u12 12) u76 76),Z281,Z281⟩,⟨(R u29 Z1505 29),Z7606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2363 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z724,Z6052,Z724,Z724⟩,Z1799,(R u49 Z2588 49),Z3616⟩,⟨⟨(R u88 Z1133 88),Z6424,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1945,Z2781,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4917 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1409,Z6831,Z1409,Z1409⟩,Z2240,Z3028⟩,⟨⟨(R u103 Z342 103),(R (R Z5027 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1553,Z7733,Z1553,Z1553⟩,(R u109 (R u103 Z2422 103) 109),(R Z3235 u64 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6156,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z1829,Z2645,Z3691⟩,⟨⟨(R u88 Z1181 88),Z6512,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u103 Z2009 103),(R u103 Z2821 103),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4955 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1443,Z6863,Z1443,Z1443⟩,(R u45 Z2297 45),Z3047⟩,⟨⟨Z491,Z5495,Z491,Z491⟩,⟨(R u93 Z1591 93),(R (R Z7802 u64 64) u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3351⟩,⟨⟨Z981,Z6220,Z981,Z981⟩,Z1852,(R u49 Z2682 49),Z3767⟩,⟨⟨Z1254,(R (R Z6568 u64 64) u128 128),Z1254,Z1254⟩,Z2044,(R (R Z2866 u24 24) u64 64),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4978 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1487 93),(R (R Z7277 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2325 109),(R Z3073 u64 64)⟩,⟨⟨(R Z560 u76 76),Z5990,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1735 u33 33),(R u113 Z2550 113),Z3491⟩,⟨⟨(R u20 Z1009 20),Z6358,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1868,Z2762,Z3855⟩,⟨⟨Z1342,Z6640,Z1342,Z1342⟩,(R (R Z2133 u97 97) u106 106),(R u113 Z2934 113),(R (R Z4839 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4902 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,(R (R Z6700 u64 64) u128 128),Z1382,Z1382⟩,Z2222,(R Z2997 u106 106)⟩,⟨⟨Z292,(R (R Z5008 u12 12) u76 76),Z292,Z292⟩,⟨(R u29 Z1509 29),Z7689,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2385 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z755 80),Z6078,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1811,(R u113 Z2602 113),Z3632⟩,⟨⟨Z1140,Z6440,Z1140,Z1140⟩,Z1962,Z2785,(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4923 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1413,Z6839,Z1413,Z1413⟩,Z2248,Z3032⟩,⟨⟨(R u103 Z346 103),(R (R Z5045 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1557 29),Z7741,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2440,(R Z3261 u128 128)⟩,⟨⟨Z927,Z6178,Z927,Z927⟩,Z1833,Z2659,Z3716⟩,⟨⟨Z1186,Z6524,Z1186,Z1186⟩,(R u103 Z2016 103),(R u103 Z2829 103),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4963 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1462 u76 76),Z6913,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u109 Z2313 109),Z3051⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5783,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1595 93),(R (R Z7829 u64 64) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2511 113),Z3385⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6242,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1856,(R u113 Z2719 113),Z3793⟩,⟨⟨(R u93 Z1286 93),Z6586,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u103 Z2058 103),(R u88 Z2873 88),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4982 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1491 93),(R (R Z7382 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2331 45),Z3086⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6004,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z1760 u97 97) u106 106),(R u113 Z2554 113),Z3528⟩,⟨⟨(R u93 Z1077 93),Z6374,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z1905 109),Z2769,Z3868⟩,⟨⟨Z1348,(R (R Z6650 u64 64) u128 128),Z1348,Z1348⟩,(R u42 Z2156 42),(R u42 Z2952 42),(R (R Z4850 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4907 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,Z6793,Z1394,Z1394⟩,Z2229,Z3006⟩,⟨⟨(R Z297 u72 72),(R (R Z5012 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1529 93),(R (R Z7704 u64 64) u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2398 45),Z3202⟩,⟨⟨(R u80 Z806 80),(R (R Z6100 u64 64) u128 128),(R u80 Z806 80),(R u80 Z806 80)⟩,Z1820,(R u113 Z2612 113),Z3644⟩,⟨⟨Z1167,Z6496,Z1167,Z1167⟩,Z1971,Z2802,(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4928 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1418 20),(R (R Z6847 u64 64) u128 128),(R u20 Z1418 20),(R u20 Z1418 20)⟩,Z2273,Z3037⟩,⟨⟨(R u65 Z434 65),(R (R Z5052 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1567 29),(R (R Z7753 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2459 u16 16) u64 64),Z3320⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6192,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1837,Z2666,Z3758⟩,⟨⟨(R u88 Z1231 88),Z6544,(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u103 Z2025 103),Z2835,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4967 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1468 29),(R (R Z7021 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2317 109),Z3056⟩,⟨⟨(R Z536 u12 12),Z5960,(R Z536 u12 12),(R Z536 u12 12)⟩,(R (R Z1629 u16 16) u64 64),Z2522,Z3452⟩,⟨⟨(R u20 Z992 20),Z6256,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1860,Z2742,Z3818⟩,⟨⟨(R u93 Z1299 93),(R (R Z6600 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u103 Z2064 103),(R u88 Z2882 88),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4989 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1495 93),(R (R Z7530 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 (R u42 Z2335 42) 45),Z3093⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6016,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1765,(R u113 Z2558 113),Z3564⟩,⟨⟨Z1095,(R (R Z6400 u64 64) u128 128),Z1095,Z1095⟩,Z1924,Z2773,Z3876⟩,⟨⟨Z1354,Z6658,Z1354,Z1354⟩,(R u42 Z2161 42),(R u42 Z2965 42),(R (R Z4858 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4872 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1359,Z6676,Z1359,Z1359⟩,Z2205,Z2985⟩,⟨⟨Z265,(R (R Z4998 u12 12) u76 76),Z265,Z265⟩,⟨(R u29 Z1502 29),Z7580,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2357 109),(R Z3103 u128 128)⟩,⟨⟨Z696,Z6032,Z696,Z696⟩,(R u103 Z1796 103),(R u49 Z2579 49),Z3613⟩,⟨⟨(R u88 Z1122 88),Z6416,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1940,Z2778,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4912 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1406,Z6812,Z1406,Z1406⟩,Z2237,Z3018⟩,⟨⟨(R Z326 u39 39),(R (R Z5023 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1534 93),(R (R Z7722 u64 64) u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3209⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6148,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,Z1825,(R u113 Z2617 113),Z3675⟩,⟨⟨(R u88 Z1178 88),Z6506,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z1976,(R u103 Z2816 103),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4952 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1428 20),Z6856,(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R (R Z2291 u76 76) u106 106),Z3044⟩,⟨⟨Z459,Z5311,Z459,Z459⟩,⟨(R u93 Z1582 93),(R (R Z7781 u64 64) u128 128),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u80 Z2479 80),Z3337⟩,⟨⟨(R Z962 u17 17),Z6212,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1849,(R Z2678 u84 84),Z3763⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),Z6556,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,Z2030,Z2852,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4975 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1484 93),(R (R Z7157 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2322 109),Z3067⟩,⟨⟨Z556,Z5980,Z556,Z556⟩,(R u88 (R u80 Z1649 80) 88),(R u49 Z2528 49),Z3460⟩,⟨⟨(R u20 Z1003 20),(R (R Z6291 u64 64) u128 128),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1865,Z2752,Z3829⟩,⟨⟨Z1329,Z6632,Z1329,Z1329⟩,(R u109 Z2121 109),(R u113 Z2927 113),(R (R Z4835 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4899 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1375,Z6692,Z1375,Z1375⟩,Z2218,Z2994⟩,⟨⟨Z282,(R (R Z5002 u12 12) u76 76),Z282,Z282⟩,⟨(R u29 Z1506 29),(R (R Z7611 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2364 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z746 u16 16),Z6058,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1800,(R u49 Z2589 49),Z3618⟩,⟨⟨(R u88 Z1134 88),Z6426,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z1947,Z2782,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4918 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1410,Z6833,Z1410,Z1410⟩,Z2241,Z3029⟩,⟨⟨Z343,(R (R Z5028 u12 12) u76 76),Z343,Z343⟩,⟨(R u29 Z1554 29),Z7734,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 (R u103 Z2423 103) 109),(R Z3258 u128 128)⟩,⟨⟨(R u20 Z894 20),Z6160,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1830,(R u20 Z2646 20),Z3708⟩,⟨⟨(R u88 Z1182 88),Z6516,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u103 Z2010 103),Z2822,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4957 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1446,(R (R Z6868 u64 64) u128 128),Z1446,Z1446⟩,(R u45 Z2299 45),Z3048⟩,⟨⟨Z502,Z5532,Z502,Z502⟩,⟨(R u93 Z1592 93),(R (R Z7807 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2506 113),Z3359⟩,⟨⟨Z982,Z6224,Z982,Z982⟩,Z1853,(R u113 Z2708 113),Z3769⟩,⟨⟨(R u29 Z1255 29),Z6578,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2047,Z2867,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4979 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z7291 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2326 109),(R Z3075 u64 64)⟩,⟨⟨(R Z561 u76 76),Z5992,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1750,(R u113 Z2551 113),Z3500⟩,⟨⟨(R u29 Z1044 29),Z6362,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1869,Z2763,Z3860⟩,⟨⟨Z1343,Z6644,Z1343,Z1343⟩,(R u42 Z2150 42),(R u113 Z2939 113),(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4903 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,Z6704,Z1388,Z1388⟩,Z2223,(R Z2998 u106 106)⟩,⟨⟨Z293,(R (R Z5009 u12 12) u76 76),Z293,Z293⟩,⟨(R u29 Z1510 29),Z7691,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2386 45),Z3158⟩,⟨⟨(R u80 Z757 80),Z6080,(R u80 Z757 80),(R u80 Z757 80)⟩,(R Z1815 u97 97),(R u113 Z2603 113),Z3633⟩,⟨⟨Z1146,(R (R Z6446 u64 64) u128 128),Z1146,Z1146⟩,Z1966,Z2786,(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4924 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1414,Z6840,Z1414,Z1414⟩,(R u42 Z2253 42),Z3033⟩,⟨⟨(R Z347 u72 72),(R (R Z5047 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1564 29),Z7742,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2456 u64 64),Z3263⟩,⟨⟨Z928,Z6182,Z928,Z928⟩,Z1834,Z2660,Z3729⟩,⟨⟨Z1193,Z6528,Z1193,Z1193⟩,(R u103 Z2021 103),(R u103 Z2830 103),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4964 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6953,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u109 Z2314 109),Z3052⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5785,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1606,(R (R Z7831 u64 64) u128 128),Z1606,Z1606⟩,(R u113 Z2512 113),Z3413⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6244,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1857,(R u113 Z2720 113),Z3794⟩,⟨⟨(R u93 Z1287 93),Z6588,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u103 Z2059 103),(R u88 Z2876 88),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4985 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1492 93),Z7490,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2332 45),Z3087⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6006,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z1761 u97 97),(R u113 Z2555 113),Z3531⟩,⟨⟨(R u93 Z1082 93),Z6378,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z1906 109),Z2770,Z3873⟩,⟨⟨Z1349,(R (R Z6651 u64 64) u128 128),Z1349,Z1349⟩,(R u42 Z2157 42),(R u42 Z2958 42),(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4908 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1395,Z6795,Z1395,Z1395⟩,Z2230,Z3009⟩,⟨⟨(R Z299 u72 72),(R (R Z5017 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1530 93),Z7706,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2409 109),(R Z3205 u128 128)⟩,⟨⟨(R u80 Z807 80),Z6120,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1821,(R u113 Z2613 113),Z3645⟩,⟨⟨(R Z1169 u24 24),Z6498,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1972,Z2805,(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4931 u12 12) u76 76),Z87,Z87⟩,⟨Z1420,Z6848,Z1420,Z1420⟩,Z2274,Z3038⟩,⟨⟨(R u65 Z446 65),(R (R Z5054 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1568 29),(R (R Z7758 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2460 u16 16) u64 64),Z3321⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6196,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1838,Z2668,Z3759⟩,⟨⟨(R u88 Z1236 88),Z6546,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u103 Z2026 103),Z2840,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4968 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1470 29),(R (R Z7026 u64 64) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2318 109),Z3060⟩,⟨⟨Z550,Z5964,Z550,Z550⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2523 49),Z3454⟩,⟨⟨(R u20 Z993 20),Z6268,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1861,Z2748,Z3820⟩,⟨⟨(R Z1304 u81 81),Z6608,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2067,(R u88 Z2885 88),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4990 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1497 93),(R (R Z7545 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 (R u42 Z2336 42) 45),Z3094⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6020,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1786 u33 33) u39 39),Z2574,Z3572⟩,⟨⟨(R Z1117 u24 24),Z6406,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1930,Z2774,Z3877⟩,⟨⟨Z1355,Z6660,Z1355,Z1355⟩,Z2189,Z2973,(R (R Z4859 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4874 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1360,Z6680,Z1360,Z1360⟩,Z2209,Z2987⟩,⟨⟨Z267,(R (R Z4999 u12 12) u76 76),Z267,Z267⟩,⟨(R u29 Z1503 29),(R (R Z7587 u64 64) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2358 109),(R Z3104 u128 128)⟩,⟨⟨(R u80 Z708 80),Z6036,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u103 Z1797 103),(R u49 Z2586 49),Z3614⟩,⟨⟨(R u88 Z1124 88),Z6420,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1941,Z2779,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4915 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R (R Z6817 u64 64) u128 128),Z1407,Z1407⟩,Z2238,Z3023⟩,⟨⟨Z340,(R (R Z5025 u12 12) u76 76),Z340,Z340⟩,⟨(R u93 Z1535 93),(R (R Z7731 u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2420 109),Z3211⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6152,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z1827,Z2626,Z3689⟩,⟨⟨(R u88 Z1179 88),Z6508,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u103 Z2004 103),Z2818,(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4953 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1431 20),Z6857,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R (R Z2292 u76 76) u106 106),Z3045⟩,⟨⟨(R u42 Z478 42),Z5452,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u93 Z1583 93),(R (R Z7786 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2482 u128 128),Z3339⟩,⟨⟨Z979,Z6216,Z979,Z979⟩,Z1850,(R Z2679 u84 84),Z3764⟩,⟨⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z6560,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,Z2041,(R (R Z2862 u24 24) u64 64),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4976 u12 12) u76 76),Z141,Z141⟩,⟨(R u93 Z1485 93),(R (R Z7214 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2323 109),Z3068⟩,⟨⟨Z557,Z5986,Z557,Z557⟩,Z1712,(R u49 Z2531 49),Z3462⟩,⟨⟨(R u20 Z1004 20),(R (R Z6292 u64 64) u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1866,Z2754,Z3830⟩,⟨⟨Z1336,Z6636,Z1336,Z1336⟩,(R u109 Z2122 109),(R u113 Z2928 113),(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4900 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1376,Z6694,Z1376,Z1376⟩,Z2219,(R Z2995 u106 106)⟩,⟨⟨Z290,(R (R Z5006 u12 12) u76 76),Z290,Z290⟩,⟨(R u29 Z1507 29),(R (R Z7617 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2365 109),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z747 u16 16),Z6060,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u103 Z1808 103),(R u49 Z2590 49),Z3619⟩,⟨⟨(R u88 Z1135 88),Z6428,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1950,Z2783,(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4920 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1411,Z6837,Z1411,Z1411⟩,Z2242,Z3030⟩,⟨⟨(R u103 Z344 103),(R (R Z5043 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1555 29),Z7735,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2424 109),(R Z3259 u128 128)⟩,⟨⟨(R Z908 u17 17),(R (R Z6168 u64 64) u128 128),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1831,(R u20 Z2647 20),Z3710⟩,⟨⟨(R u88 Z1183 88),Z6518,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u103 Z2013 103),(R u103 Z2823 103),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4960 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1452,(R (R Z6873 u64 64) u128 128),Z1452,Z1452⟩,(R u45 Z2306 45),Z3049⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5757,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1593 93),(R (R Z7811 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2507 113),Z3375⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z6232 u64 64) u128 128),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1854,(R u113 Z2713 113),Z3771⟩,⟨⟨(R Z1278 u17 17),Z6580,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R (R Z2053 u8 8) u39 39),(R u88 Z2870 88),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4980 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1489 93),Z7344,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2328 109),Z3080⟩,⟨⟨(R Z562 u76 76),Z5996,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1751,(R u113 Z2552 113),Z3501⟩,⟨⟨(R u93 Z1070 93),Z6366,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1870,Z2764,Z3861⟩,⟨⟨Z1345,Z6648,Z1345,Z1345⟩,(R u42 Z2151 42),Z2942,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4904 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1389,(R (R Z6708 u64 64) u128 128),Z1389,Z1389⟩,Z2224,Z2999⟩,⟨⟨(R Z294 u72 72),(R (R Z5010 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1527 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2394 45),(R Z3181 u64 64)⟩,⟨⟨(R u80 Z758 80),Z6084,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1818,(R u113 Z2604 113),Z3635⟩,⟨⟨Z1148,(R (R Z6448 u64 64) u128 128),Z1148,Z1148⟩,Z1967,Z2787,(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4926 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1415 20),Z6841,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u42 Z2254 42),Z3034⟩,⟨⟨(R u1 Z408 1),(R (R Z5049 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1565 29),(R (R Z7747 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2457 u16 16),Z3318⟩,⟨⟨Z929,Z6184,Z929,Z929⟩,Z1835,Z2662,Z3735⟩,⟨⟨Z1200,(R (R Z6532 u64 64) u128 128),Z1200,Z1200⟩,(R u103 Z2022 103),(R u103 Z2832 103),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4965 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z6991 u64 64) u128 128),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u109 Z2315 109),Z3054⟩,⟨⟨Z512,Z5869,Z512,Z512⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7832 u64 64) u128 128),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2515 113),Z3427⟩,⟨⟨(R Z988 u81 81),Z6250,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1858,Z2731,Z3799⟩,⟨⟨(R u93 Z1292 93),Z6592,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u103 Z2061 103),Z2878,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4987 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),(R (R Z7500 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2333 45),Z3088⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6008,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z1762 u97 97) u106 106),(R u113 Z2556 113),Z3536⟩,⟨⟨(R u93 Z1083 93),Z6386,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 (R u103 Z1911 103) 109),Z2771,Z3874⟩,⟨⟨Z1350,(R (R Z6652 u64 64) u128 128),Z1350,Z1350⟩,(R u42 Z2158 42),Z2959,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4909 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1400,(R (R Z6805 u64 64) u128 128),Z1400,Z1400⟩,Z2232,Z3011⟩,⟨⟨Z300,(R (R Z5018 u12 12) u76 76),Z300,Z300⟩,⟨(R u93 Z1531 93),Z7710,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 (R u103 Z2410 103) 109),(R Z3206 u128 128)⟩,⟨⟨(R u80 Z813 80),Z6126,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1822,(R u113 Z2614 113),Z3647⟩,⟨⟨(R Z1170 u24 24),Z6500,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1973,Z2809,(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4933 u12 12) u76 76),Z88,Z88⟩,⟨(R u20 Z1422 20),Z6849,(R u20 Z1422 20),(R u20 Z1422 20)⟩,Z2276,Z3041⟩,⟨⟨(R u65 Z447 65),(R (R Z5055 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1569 29),Z7769,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2461 u16 16) u64 64),Z3331⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6200,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1846,Z2671,Z3760⟩,⟨⟨(R u88 Z1242 88),Z6548,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u103 Z2027 103),Z2841,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4969 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1474 29),(R (R Z7030 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2319 109),Z3061⟩,⟨⟨Z551,Z5968,Z551,Z551⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2524 49),Z3455⟩,⟨⟨(R u20 Z997 20),Z6272,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1862,Z2749,Z3821⟩,⟨⟨Z1307,(R (R Z6626 u64 64) u128 128),Z1307,Z1307⟩,Z2070,(R Z2887 u128 128),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4991 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1498 93),(R (R Z7551 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2337 45),Z3098⟩,⟨⟨Z671,Z6024,Z671,Z671⟩,(R (R Z1787 u33 33) u39 39),Z2575,Z3589⟩,⟨⟨(R Z1118 u24 24),Z6408,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1931,Z2775,Z3878⟩,⟨⟨Z1356,Z6664,Z1356,Z1356⟩,Z2197,Z2976,(R (R Z4864 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4875 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1368,(R (R Z6686 u64 64) u128 128),Z1368,Z1368⟩,Z2212,Z2990⟩,⟨⟨Z272,(R (R Z5000 u12 12) u76 76),Z272,Z272⟩,⟨(R u29 Z1504 29),Z7589,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2359 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z722,Z6046,Z722,Z722⟩,(R u103 Z1798 103),(R u49 Z2587 49),Z3615⟩,⟨⟨(R u88 Z1125 88),Z6422,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1943,Z2780,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4916 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1408,Z6829,Z1408,Z1408⟩,Z2239,Z3026⟩,⟨⟨(R u103 Z341 103),(R (R Z5026 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1536 93),(R (R Z7732 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2421 109),(R Z3234 u64 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6154,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,Z1828,Z2628,Z3690⟩,⟨⟨(R u88 Z1180 88),Z6510,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u103 Z2008 103),(R u103 Z2819 103),(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4954 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1440,(R (R Z6862 u64 64) u128 128),Z1440,Z1440⟩,(R (R Z2294 u76 76) u106 106),Z3046⟩,⟨⟨(R Z480 u12 12),Z5462,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1590 93),Z7797,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2490 49),Z3341⟩,⟨⟨Z980,Z6218,Z980,Z980⟩,Z1851,(R Z2680 u84 84),Z3765⟩,⟨⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z6564,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,Z2042,(R (R Z2864 u24 24) u64 64),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4977 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z7247 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2324 109),Z3072⟩,⟨⟨Z558,Z5988,Z558,Z558⟩,(R u42 Z1723 42),(R u113 Z2549 113),Z3465⟩,⟨⟨(R u20 Z1005 20),Z6350,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1867,Z2757,Z3854⟩,⟨⟨Z1341,Z6638,Z1341,Z1341⟩,(R u109 Z2128 109),(R u113 Z2933 113),(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4901 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1380,Z6696,Z1380,Z1380⟩,Z2220,(R Z2996 u106 106)⟩,⟨⟨Z291,(R (R Z5007 u12 12) u76 76),Z291,Z291⟩,⟨(R u29 Z1508 29),(R (R Z7622 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2383 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z748 u16 16),Z6068,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u103 Z1809 103),(R u49 Z2591 49),Z3620⟩,⟨⟨(R u88 Z1137 88),Z6432,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z1956,Z2784,(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4922 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1412,(R (R Z6838 u64 64) u128 128),Z1412,Z1412⟩,(R u42 Z2243 42),Z3031⟩,⟨⟨(R u103 Z345 103),(R (R Z5044 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1556 29),(R (R Z7740 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2435,(R Z3260 u128 128)⟩,⟨⟨Z926,Z6172,Z926,Z926⟩,Z1832,Z2649,Z3715⟩,⟨⟨(R u88 Z1184 88),Z6520,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u103 Z2015 103),(R u103 Z2827 103),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4962 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z6882 u64 64) u128 128),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u45 Z2312 45),Z3050⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5775,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1594 93),(R (R Z7822 u64 64) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2508 113),Z3382⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6238,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1855,(R u113 Z2714 113),Z3774⟩,⟨⟨(R u93 Z1281 93),Z6584,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u103 Z2057 103),Z2872,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4981 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1490 93),(R (R Z7352 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 (R u42 Z2330 42) 45),Z3081⟩,⟨⟨(R Z563 u76 76),Z6000,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z1759 u97 97) u106 106),(R u113 Z2553 113),Z3506⟩,⟨⟨(R u93 Z1076 93),Z6368,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u103 Z1899 103) 109),Z2768,Z3866⟩,⟨⟨Z1347,(R (R Z6649 u64 64) u128 128),Z1347,Z1347⟩,(R u42 Z2152 42),Z2946,(R (R Z4849 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4906 u12 12) u76 76),Z35,Z35⟩,⟨Z1391,(R (R Z6712 u64 64) u128 128),Z1391,Z1391⟩,Z2225,Z3005⟩,⟨⟨(R Z296 u72 72),(R (R Z5011 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1528 93),Z7703,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2395 45),(R Z3182 u64 64)⟩,⟨⟨Z776,(R (R Z6098 u64 64) u128 128),Z776,Z776⟩,Z1819,(R u113 Z2605 113),Z3642⟩,⟨⟨Z1164,Z6494,Z1164,Z1164⟩,Z1969,Z2796,(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4927 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1417,Z6842,Z1417,Z1417⟩,(R Z2267 u12 12),Z3035⟩,⟨⟨(R u1 Z414 1),(R (R Z5051 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1566 29),Z7748,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2458 u16 16) u64 64),Z3319⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6190,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1836,Z2665,Z3756⟩,⟨⟨(R u88 Z1229 88),Z6536,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u103 Z2024 103),(R u103 Z2833 103),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4966 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z7015 u64 64) u128 128),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u109 Z2316 109),Z3055⟩,⟨⟨Z531,Z5956,Z531,Z531⟩,(R (R Z1628 u24 24) u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3451⟩,⟨⟨(R u20 Z991 20),Z6252,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1859,Z2734,Z3813⟩,⟨⟨(R u93 Z1293 93),Z6596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u103 Z2062 103),(R u88 Z2879 88),(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4988 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1494 93),(R (R Z7521 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 (R u42 Z2334 42) 45),Z3092⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6012,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1763 u97 97) u106 106),(R u113 Z2557 113),Z3559⟩,⟨⟨(R Z1091 u81 81),(R (R Z6398 u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u109 (R u103 Z1912 103) 109),Z2772,Z3875⟩,⟨⟨Z1353,Z6656,Z1353,Z1353⟩,(R u42 Z2159 42),(R u42 Z2962 42),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4910 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1402,Z6807,Z1402,Z1402⟩,Z2235,Z3012⟩,⟨⟨(R Z321 u8 8),(R (R Z5019 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1532 93),(R (R Z7711 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2411 109),(R Z3207 u128 128)⟩,⟨⟨(R u80 Z819 80),Z6144,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1823,(R u113 Z2615 113),Z3649⟩,⟨⟨(R u88 Z1175 88),Z6502,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z1974,(R Z2810 u39 39),(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4934 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1424 20),Z6850,(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2285,Z3042⟩,⟨⟨(R u65 Z452 65),(R (R Z5056 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1580 93),Z7770,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u80 Z2468 80),Z3333⟩,⟨⟨(R Z934 u81 81),Z6208,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1847,(R Z2676 u84 84),Z3761⟩,⟨⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6552,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,(R u103 Z2028 103),Z2843,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4970 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1477 29),(R (R Z7036 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2320 109),Z3062⟩,⟨⟨Z554,Z5974,Z554,Z554⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2525 49),Z3456⟩,⟨⟨(R u20 Z998 20),Z6276,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1863,Z2750,Z3823⟩,⟨⟨Z1322,(R (R Z6628 u64 64) u128 128),Z1322,Z1322⟩,(R Z2082 u72 72),(R u49 Z2895 49),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,(R (R Z4993 u12 12) u76 76),Z244,Z244⟩,⟨(R u93 Z1499 93),(R (R Z7556 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2338 45),(R Z3100 u128 128)⟩,⟨⟨(R Z694 u16 16),(R (R Z6026 u64 64) u128 128),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1788 u33 33) u39 39),(R u49 Z2576 49),Z3595⟩,⟨⟨(R Z1119 u24 24),Z6410,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1936,Z2776,Z3879⟩,⟨⟨Z1357,Z6668,Z1357,Z1357⟩,Z2198,Z2979,(R (R Z4865 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18983 ok18983)
