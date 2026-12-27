import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s21245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 253979) (lf 116559775957036) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 17181868148) (lf 4094074909) (lf 4094074909)) (lf 6241755165)) (node (node (lf 79791760605869320014209030) (lf 7379382255796850196496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 1671244) (lf 57728185999397) (lf 57728185999397)) (lf 126458200121478) (lf 7449944167)) (node (node (lf 96216999387275) (lf 7084360455804573614104) (lf 96216999387275) (lf 96216999387275)) (node (lf 11745468585) (lf 9002893888271801679880) (lf 11745468585) (lf 11745468585)) (lf 8117504253868195217548) (lf 2105581)) (node (node (lf 7822230218758660702340) (lf 7379481342685233922078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 7305658333195195957270) (lf 105015777091751) (lf 105015777091751)) (lf 135804250415303) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 10551816850382935736334) (lf 116559910174766) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581247) (lf 7674674288259443916838) (lf 1581247) (lf 1581247)) (lf 1843297)) (node (node (lf 7379454317793297612932) (lf 92368640737296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637749925) (lf 16509788278) (lf 15637749925) (lf 15637749925)) (lf 57729259970569) (lf 9076870068535266164902)) (node (node (lf 44531361882121) (lf 7896161310237346398232) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 1153049057083326472) (lf 3691421747) (lf 3691421747)) (lf 15101206729) (lf 7852433461)) (node (node (lf 100615985504407) (lf 109961766567966) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 135251071254566) (lf 3825655861) (lf 3825655861)) (lf 6510288983) (lf 3195157))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 105565330604086) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559289) (lf 8560262128882793775160) (lf 17248559289) (lf 17248559289)) (lf 1153045214564942032)) (node (node (lf 42334217805837) (lf 100065222246416) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 114358336749576) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 59930162339885)) (node (node (lf 12013707411) (lf 6715398554930970476572) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 8560226075896518934540) (lf 101716973740197) (lf 101716973740197)) (lf 102762974726248130400632900) (lf 7986913385)) (node (node (lf 7896026205551489900678) (lf 7084369471799921393704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 17181474884) (lf 106115288719541) (lf 106115288719541)) (lf 123709622493385) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 112163071557696) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276964864197) (lf 9002947965552190685254) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7852630117)) (node (node (lf 6346382602072256233604) (lf 7526974227183351070744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 7969741112153366380552) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 16040943791)) (node (node (lf 99516339626131) (lf 109961632350236) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 101165002326036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9003002018649834406036) (lf 140753998954686)) (node (node (lf 101715094462613) (lf 1376296) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 129756868477016) (lf 516147) (lf 516147)) (lf 1007711) (lf 3359023)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 1269907) (lf 7084369475098456277038) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 8560036937906308562980) (lf 12685058221) (lf 12685058221)) (lf 14832804045)) (node (node (lf 92919001325703) (lf 7895891089861657165840) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766245) (lf 1736788) (lf 11342766245) (lf 11342766245)) (lf 57729259987013) (lf 7449927719)) (node (node (lf 96217938911371) (lf 100065759117336) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581231) (lf 8560181037701221892104) (lf 1581231) (lf 1581231)) (lf 8707854109071898083468) (lf 1908945)) (node (node (lf 30238247673875) (lf 95668115193886) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 91270471270436) (lf 135802102669463) (lf 135802102669463)) (lf 135804116066455) (lf 3260681))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 8264961099116549947444) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 8560226090190170095654) (lf 12819226783) (lf 12819226783)) (lf 12986944728738600517712)) (node (node (lf 1006739467) (lf 6715389541134645952528) (lf 1006739467) (lf 1006739467)) (node (lf 12416524425) (lf 78074452492296) (lf 12416524425) (lf 12416524425)) (lf 57730333745161) (lf 13282128667113555558440)) (node (node (lf 1225023080250834952) (lf 6420178592157042720796) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308936883) (lf 108861046964236) (lf 16308936883) (lf 16308936883)) (lf 5839167571) (lf 134706416615604)) (node (node (lf 118209782161559) (lf 117658348077086) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772715033) (lf 114361557975096) (lf 31339772715033) (lf 31339772715033)) (lf 6510288981) (lf 3277079))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1543626759) (lf 1543626759)) (node (lf 810742502202318980) (lf 109963377180726) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 11953940561512800755716) (lf 1153055657374416952) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1594336947366314084)) (node (node (lf 112709673787531) (lf 7527172381168909221904) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068316684945203691532) (lf 135249057988616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 128106595131529) (lf 15906726061)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 107761669537806) (lf 134702322573461) (lf 134702322573461)) (lf 119311307530389) (lf 7852597337)) (node (node (lf 31337759301653) (lf 105564391079976) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 130855172161606) (lf 106115288719513) (lf 106115288719513)) (lf 1008925627905638600) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531660455) (lf 1572928) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1026937276964839556) (lf 8560262142076933308496) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7852564517)) (node (node (lf 7527046286980775231620) (lf 86871619387416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328842320922066958) (lf 1153012773199069192) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 59928551661581) (lf 16040943791)) (node (node (lf 99516339658901) (lf 117658213859356) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 135249863294996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1761367) (lf 2105537)) (node (node (lf 119309428007063) (lf 7084369473998944649260) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 17181638744) (lf 1564861) (lf 1564861)) (lf 1810635) (lf 3424565)))) (node (node (node (node (lf 80273610948740) (lf 3227973) (lf 80273610948740) (lf 80273610948740)) (node (lf 10478164998020038606868) (lf 105564793733166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 7969822192339821985828) (lf 4362592311) (lf 4362592311)) (lf 6510338079)) (node (node (lf 92919001325701) (lf 85771570872336) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524455) (lf 123159530176596) (lf 12416524455) (lf 12416524455)) (lf 44535120453641) (lf 15638257863)) (node (node (lf 783705509597364358) (lf 7822320290746845429784) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953428113) (lf 8560226073697495678984) (lf 12953428113) (lf 12953428113)) (lf 53331750363153) (lf 111830139851395719213236274)) (node (node (lf 47830836371475) (lf 98966650126366) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 127554355527716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076770979996205891734) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 109963242962996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 9003056034351061729318) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1585320401323098192)) (node (node (lf 13624270987) (lf 7822194185559232315408) (lf 13624270987) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 6124994647185017716744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 110514274869385) (lf 1049465172316979368)) (node (node (lf 14026940559) (lf 86871887822876) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 135249326424076) (lf 1482805) (lf 1482805)) (lf 14295916691) (lf 2023543)) (node (node (lf 100615985488007) (lf 117658348077086) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 134152767569976) (lf 35737953542169) (lf 35737953542169)) (lf 6510288921) (lf 3440925))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631049348) (lf 1490998) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 1153030369411907652) (lf 125907840344261) (lf 125907840344261)) (lf 1925351)) (node (node (lf 86321394720901) (lf 112159850332176) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 7969732104954111623176) (lf 95119232770189) (lf 95119232770189)) (lf 7969930299079227113608) (lf 15906480301)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 127552879132686) (lf 101716973625493) (lf 101716973625493)) (lf 121510599237781) (lf 1693418338862694456)) (node (node (lf 48932092846103) (lf 7822320299542938452008) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992488) (lf 118761215164496) (lf 864792845495992488) (lf 864792845495992488)) (lf 1008925627905540248) (lf 3211559))) (node (node (node (lf 40133315338247) (lf 3539321) (lf 40133315338247) (lf 40133315338247)) (node (lf 1384489) (lf 112163608428616) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858438) (lf 1153055658985029712) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15638241445)) (node (node (lf 25839664226315) (lf 92369177608216) (lf 25839664226315) (lf 25839664226315)) (node (lf 11745452175) (lf 7969822176946659196936) (lf 11745452175) (lf 11745452175)) (lf 130305886871749) (lf 17248936169)) (node (node (lf 117110136316053) (lf 6715371534432717832222) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 91269531746326) (lf 31339772698647) (lf 31339772698647)) (lf 65426915254295) (lf 3195139)) (node (node (lf 119309428007049) (lf 105564659515436) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 135255500439656) (lf 1564843) (lf 1564843)) (lf 1728715) (lf 3506487)))) (node (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873428) (lf 7822338317239982850094) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 8560262117887677497380) (lf 4228309023) (lf 4228309023)) (lf 15101321375)) (node (node (lf 110512261243017) (lf 86871082516496) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 13959913552) (lf 128105521160359) (lf 128105521160359)) (lf 57729796874309) (lf 16040911015)) (node (node (lf 1187857) (lf 112160387203096) (lf 1187857) (lf 1187857)) (node (lf 1581225) (lf 8560262102494514708488) (lf 1581225) (lf 1581225)) (lf 114912724066449) (lf 16577880243)) (node (node (lf 87421443301523) (lf 105563719991326) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 108862791794726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287348821) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923201055662084) (lf 112162266251316) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 175926223028280) (lf 7674737348549831868472) (lf 175926223028280) (lf 175926223028280)) (lf 141302345441489)) (node (node (lf 24740957888523) (lf 98965710602256) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 91268592222216) (lf 15772000427) (lf 15772000427)) (lf 128107668906183) (lf 15906726059)) (node (node (lf 936828446616682632) (lf 7379472334386467536924) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 8560117989505461846028) (lf 64325255864357) (lf 64325255864357)) (lf 64327403610181) (lf 16577781975)) (node (node (lf 6715326495144419672198) (lf 95668786282536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 114362363281476) (lf 35737953443865) (lf 35737953443865)) (lf 119311441764505) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 10847144907794660253702) (lf 109964048269376) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907571875973) (lf 9002947964452679057476) (lf 125907571875973) (lf 125907571875973)) (lf 7315726437)) (node (node (lf 95118293049477) (lf 116557896908816) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 1153011673687425032) (lf 12684992653) (lf 12684992653)) (lf 8560262142083443753096) (lf 201218077835366)) (node (node (lf 83418980840614172431630340) (lf 105563585773596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 7969822180245194080270) (lf 134702859460773) (lf 134702859460773)) (lf 121510330671253) (lf 17249001711)) (node (node (lf 48932092846089) (lf 112161460944936) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845361676440) (lf 134154378182736) (lf 864792845361676440) (lf 864792845361676440)) (lf 1007709) (lf 3326247))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 116561655005256) (lf 31338833174537) (lf 31338833174537)) (lf 126458200129735) (lf 16443547845)) (node (node (lf 25840603750407) (lf 7084333434206809341976) (lf 25840603750407) (lf 25840603750407)) (node (lf 16040452239) (lf 1153022668803866632) (lf 16040452239) (lf 16040452239)) (lf 114912724033677) (lf 2105583)) (node (node (lf 117110136283269) (lf 7084324430306089467934) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 118757322850326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 135804250415315) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 112161729380396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 134156391448686) (lf 4362575925) (lf 4362575925)) (lf 6510321749) (lf 3473723))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3440961) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 221203) (lf 117659287601196) (lf 221203) (lf 221203)) (node (lf 4094009373) (lf 17181884534) (lf 4094009373) (lf 4094009373)) (lf 15101305045)) (node (node (lf 79791760605869320014209028) (lf 7526956208386795044880) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 116561923440716) (lf 57727112224777) (lf 57727112224777)) (lf 1646665) (lf 7047274567)) (node (node (lf 87420906365063) (lf 7379508360984463310872) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745468561) (lf 1153029265873731592) (lf 11745468561) (lf 11745468561)) (lf 8707800064226900869260) (lf 1941713)) (node (node (lf 7822230220957683957892) (lf 7527055295275178770462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 1153012774138593302) (lf 105015777091735) (lf 105015777091735)) (lf 119311441649815) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 123156980039726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 7969822193439333613606) (lf 12819292335) (lf 12819292335)) (lf 53332690018385)) (node (node (lf 7379454317793767399558) (lf 7895963147455695224848) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 2097307) (lf 101716168319113) (lf 101716168319113)) (lf 57730333810761) (lf 1908841)) (node (node (lf 1224988445433233416) (lf 116558433779736) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7717953587) (lf 78074720927756) (lf 7717953587) (lf 7717953587)) (lf 15101206673) (lf 134706483601589)) (node (node (lf 118208171548823) (lf 112160789856286) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558569) (lf 17181229094) (lf 35737953558569) (lf 35737953558569)) (lf 53332287348761) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 7822284278442500816950) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1153040264211398712) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1153045214564909264)) (node (node (lf 81000833945388945089052676) (lf 7527136352371890192400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 118756383326216) (lf 59926403964965) (lf 59926403964965)) (lf 114912455598217) (lf 1639370194860933196)) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8707836057283482812428) (lf 101716973740181) (lf 101716973740181)) (lf 102762974726248130400632852) (lf 7986913337)) (node (node (lf 7896026205551422750854) (lf 7379517376979811090472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 114362497499206) (lf 101717107974313) (lf 101717107974313)) (lf 123709622493337) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 112163071557696) (lf 100616656707719) (lf 100616656707719)) (node (lf 954875284611965060) (lf 1153035867104346182) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315693637)) (node (node (lf 7526974222789667537028) (lf 85772107743256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 8560036922513145774088) (lf 61026049777679) (lf 61026049777679)) (lf 59928820162629) (lf 1958119)) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 108861583835156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9002984002601856041108) (lf 140753462083774)) (node (node (lf 119307280507029) (lf 116559507521576) (lf 119307280507029) (lf 119307280507029)) (node (lf 516139) (lf 130856380121176) (lf 516139) (lf 516139)) (lf 1007699) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 7379517380278345973806) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 8707610890496253411364) (lf 12685058205) (lf 12685058205)) (lf 14832803997)) (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 1753174) (lf 101716168335525) (lf 101716168335525)) (lf 40136939708425) (lf 6912794663)) (node (node (lf 96217938911367) (lf 105563317338136) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433745) (lf 9002902895471056437256) (lf 1433745) (lf 1433745)) (lf 1712209) (lf 2105553)) (node (node (lf 30238650343447) (lf 7084360459103108497438) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 101166076067876) (lf 135801968418967) (lf 135801968418967)) (lf 9076798002144061571270) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 105565196386356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564847) (lf 9002947947960004640806) (lf 1564847) (lf 1564847)) (lf 1585320401457348696)) (node (node (lf 9597722763) (lf 7084324422609508073488) (lf 9597722763) (lf 9597722763)) (node (lf 15637881001) (lf 81372987424776) (lf 15637881001) (lf 15637881001)) (lf 114912455614661) (lf 15638257865)) (node (node (lf 79724190736521) (lf 6715326497336932417564) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 114358605185036) (lf 12282388627) (lf 12282388627)) (lf 7718215763) (lf 134706416484532)) (node (node (lf 100615985488019) (lf 1294366) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 118759604551736) (lf 3825655849) (lf 3825655849)) (lf 53332287332377) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631073957) (lf 112162400469046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953940565910847266820) (lf 7674737355146901635140) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892581)) (node (node (lf 95118293049483) (lf 109960827043856) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234469) (lf 17180983304) (lf 11611234469) (lf 11611234469)) (lf 128107668971721) (lf 130307900154029)) (node (node (lf 29139004465171) (lf 7822230220953321111580) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 108861181181966) (lf 103916265447589) (lf 103916265447589)) (lf 117112149942421) (lf 7852597305)) (node (node (lf 48929945346069) (lf 7896071247040891846696) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703145) (lf 134153707094086) (lf 106115288703145) (lf 106115288703145)) (lf 8265118743802991411352) (lf 3260709))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 116561118134336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 8707836094666878156880) (lf 1630279) (lf 1630279)) (lf 6778560549)) (node (node (lf 7527046286980976582788) (lf 7084306412609045069848) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567594852366) (lf 7231952413996934955016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 100344237589254090412032012) (lf 16040960233)) (node (node (lf 117108525703317) (lf 1277980) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 17181081620) (lf 1499191) (lf 1499191)) (lf 48934106587207) (lf 17248821441)) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 129757942218856) (lf 1548467) (lf 1548467)) (lf 1827027) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606860) (lf 105564793733166) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 8560118002699601379364) (lf 4362592303) (lf 4362592303)) (lf 6376054815)) (node (node (lf 110511187370117) (lf 85771570872336) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342766217) (lf 10402988040) (lf 11342766217) (lf 11342766217)) (lf 57730333745223) (lf 15638257831)) (node (node (lf 783713206245908618) (lf 7896107267041817853976) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1581229) (lf 8781587002582412951560) (lf 1581229) (lf 1581229)) (lf 1513254010118275088) (lf 16577896691)) (node (node (lf 47832447049751) (lf 7084369466302363254814) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 135250937036836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798002144061472918) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 7822320306140008218676) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 1153049059096592422) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 123710025179345)) (node (node (lf 13624500363) (lf 94567664025616) (lf 13624500363) (lf 13624500363)) (node (lf 3154485291) (lf 7305586267904576503816) (lf 3154485291) (lf 3154485291)) (lf 119311039013063) (lf 1925227)) (node (node (lf 9731940489) (lf 7379454319987958022172) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 17181016076) (lf 29140480991253) (lf 29140480991253)) (lf 14430134419) (lf 7986667575)) (node (node (lf 118208171532423) (lf 7379472340983537303592) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 135252279214136) (lf 4362543157) (lf 4362543157)) (lf 5973286937) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7969930296323065118788) (lf 112713432342661) (lf 112713432342661)) (lf 1990887)) (node (node (lf 112709673787525) (lf 112159850332176) (lf 112709673787525) (lf 112709673787525)) (node (lf 12684992677) (lf 8560027915313891016712) (lf 12684992677) (lf 12684992677)) (lf 8560226109437932765320) (lf 130307497500845)) (node (node (lf 29139004465157) (lf 7379562406379015110684) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 135249460641806) (lf 134702591025317) (lf 134702591025317)) (lf 134704738771141) (lf 1693418338057388088)) (node (node (lf 31337759285257) (lf 7896107275837910876200) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 127557308317776) (lf 864792845495992472) (lf 864792845495992472)) (lf 1008925627771322520) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 7822338331533634011208) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468229559387742214) (lf 1153055659521900632) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16443613413)) (node (node (lf 25839664226311) (lf 7527046284777389129752) (lf 25839664226311) (lf 25839664226311)) (node (lf 12819226791) (lf 8560117987306438590472) (lf 12819226791) (lf 12819226791)) (lf 112713566560397) (lf 16040927441)) (node (node (lf 99516339626117) (lf 7084306415907579953182) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 101165136543766) (lf 65424633159703) (lf 65424633159703)) (lf 65426780905495) (lf 3219847)) (node (node (lf 828746454143238280) (lf 7527172396562072010796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 17181769832) (lf 1466539) (lf 1466539)) (lf 1663131) (lf 3522871)))) (node (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651873420) (lf 112161863598126) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 8707908128071660404772) (lf 4228243487) (lf 4228243487)) (lf 1827031)) (node (node (lf 6198790635083801870468) (lf 86871082516496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 15570526312) (lf 128104447402121) (lf 128104447402121)) (lf 44535120437257) (lf 16577781959)) (node (node (lf 9346855575561) (lf 116558433779736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1384593) (lf 1153040260990173192) (lf 1384593) (lf 1384593)) (lf 15101206733) (lf 1108019665060905138)) (node (node (lf 100615582834835) (lf 7822284265248361283614) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 114360350015526) (lf 1515577) (lf 1515577)) (lf 5973401685) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599102173188) (lf 116560312827956) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 175926223011896) (lf 8560181064089500958776) (lf 175926223011896) (lf 175926223011896)) (lf 9445746397716005191888)) (node (node (lf 24740957921293) (lf 98965710602256) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452171) (lf 101164197019656) (lf 11745452171) (lf 11745452171)) (lf 119310502125705) (lf 16040943819)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 9002839847275296391180) (lf 64324987297813) (lf 64324987297813)) (lf 48933972254741) (lf 16577781943)) (node (node (lf 7895918115861830975622) (lf 7379508369780556333096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 118760409858116) (lf 4362543145) (lf 4362543145)) (lf 123709622509769) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192706764806) (lf 7822320312737077985344) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125908377247941) (lf 8707836088069808390212) (lf 125908377247941) (lf 125908377247941)) (lf 7852597349)) (node (node (lf 112710479093893) (lf 117657408552976) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218125) (lf 6789149491433807593480) (lf 15906218125) (lf 15906218125)) (lf 15772262603) (lf 1648378493627318318)) (node (node (lf 86321931657363) (lf 7527172387765978988572) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460757) (lf 9002839848374808018958) (lf 134702859460757) (lf 134702859460757)) (lf 134704470204565) (lf 17249001663)) (node (node (lf 10330573028832560988180) (lf 7822338313941447966760) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516157) (lf 135253889826896) (lf 516157) (lf 516157)) (lf 761883) (lf 3457321))) (node (node (node (lf 79791760533807327459983364) (lf 5756068777307456864272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 117661166649416) (lf 57728185999399) (lf 57728185999399)) (lf 117661167575174) (lf 16443547813)) (node (node (lf 9961376916589078724614) (lf 95667712540696) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384971407) (lf 7305793433487435923464) (lf 131403384971407) (lf 131403384971407)) (lf 121509793800333) (lf 1958097)) (node (node (lf 6641530511650192507012) (lf 94568603549726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 127553416003606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 119311441748119) (lf 3449251)) (node (node (lf 972878684850667656) (lf 116559775957036) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 135255903092846) (lf 4362575917) (lf 4362575917)) (lf 6510321741) (lf 3506491))))) (node (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 1286299) (lf 7084360467899201519662) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 6789149506826970382372) (lf 12953559221) (lf 12953559221)) (lf 15101305037)) (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 117661435084876) (lf 57728185999369) (lf 57728185999369)) (lf 44535120453701) (lf 7047274535)) (node (node (lf 96216999387271) (lf 98966247473176) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433773) (lf 7674737322161552801800) (lf 1433773) (lf 1433773)) (lf 8707854109071898132620) (lf 17248886993)) (node (node (lf 7822230220957885309060) (lf 95668115193886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 7674674279463350894614) (lf 101717107859607) (lf 101717107859607)) (lf 135804250415255) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 7084369478396991160372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 8560118003799113007142) (lf 12819292319) (lf 12819292319)) (lf 53332555800657)) (node (node (lf 7379454317793767399556) (lf 92368640737296) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 76974940848136) (lf 128105521160357) (lf 128105521160357)) (lf 48933703852041) (lf 7047274537)) (node (node (lf 1225023080250851340) (lf 117657945423896) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282405043) (lf 90169349013516) (lf 12282405043) (lf 12282405043)) (lf 1008921229187940496) (lf 134705544077493)) (node (node (lf 100615582834823) (lf 112160789856286) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 107764488110136) (lf 35737953558553) (lf 35737953558553)) (lf 5973401625) (lf 3162391))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 8265006136212335362102) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8707908139066776682552) (lf 1613893) (lf 1613893)) (lf 1153045214430691536)) (node (node (lf 81000834017446539126980612) (lf 105562780467216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 127552476479496) (lf 59927477723173) (lf 59927477723173)) (lf 128107668906181) (lf 13429720636300764741676)) (node (node (lf 12013723795) (lf 95667980976156) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 82472901722126) (lf 99517816152213) (lf 99517816152213)) (lf 119311307530437) (lf 7986815065)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 118760544075846) (lf 101717107974297) (lf 101717107974297)) (lf 119311307448473) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 116561118134336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649892996) (lf 8560262136579375169606) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693605)) (node (node (lf 7527046280383705464964) (lf 7084261376612771282968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142112669538808283150) (lf 8707610875103090622472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 44535388872717) (lf 16040911023)) (node (node (lf 117110136283283) (lf 112160655638556) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 118757188632596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003002017000365523092) (lf 135255903944894)) (node (node (lf 101715094462601) (lf 98967589650476) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 134154915053656) (lf 417835) (lf 417835)) (lf 1827037) (lf 3506479)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 100067235512366) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9002758795676143108132) (lf 12684992669) (lf 12684992669)) (lf 14832738461)) (node (node (lf 84122371432581) (lf 7084252365015470014480) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 1835104) (lf 92919941079177) (lf 92919941079177)) (lf 48933703852103) (lf 16040927463)) (node (node (lf 6420178585566483398790) (lf 105563317338136) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953428137) (lf 1153030365385375752) (lf 12953428137) (lf 12953428137)) (lf 53331750395977) (lf 1153052362330144976)) (node (node (lf 47830836387863) (lf 7379508364282998194206) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 114360215797796) (lf 135801968320663) (lf 135801968320663)) (lf 8191327264458147414166) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 8265006135112823734324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564831) (lf 8560262118987189125158) (lf 1564831) (lf 1564831)) (lf 1585320401457348688)) (node (node (lf 13624254603) (lf 7379472327789397770256) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 7674512142180183867400) (lf 15637749897) (lf 15637749897)) (lf 119310502125765) (lf 15638241481)) (node (node (lf 9731956877) (lf 7084261378811794538524) (lf 9731956877) (lf 9731956877)) (node (lf 16308953267) (lf 118756651761676) (lf 16308953267) (lf 16308953267)) (lf 14430150867) (lf 1103514964915290292)) (node (node (lf 118208171532435) (lf 7896161313535881281566) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 127555697705016) (lf 3825655833) (lf 3825655833)) (lf 5973385241) (lf 3375389))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 1026915284316102788) (lf 112162400469046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11953940565911115702276) (lf 8560181070686570725444) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1925349)) (node (node (lf 112710479093899) (lf 7822320286348798918672) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234445) (lf 6125057697579801018376) (lf 11611234445) (lf 11611234445)) (lf 119311039013001) (lf 15906676941)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 114358739402766) (lf 103916265447573) (lf 103916265447573)) (lf 121510599237829) (lf 7852466233)) (node (node (lf 31337759301641) (lf 105564391079976) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 135253218738246) (lf 106115288703129) (lf 106115288703129)) (lf 1008925627905638552) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981128999046) (lf 117660629778496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468220762355195910) (lf 1153040265822011472) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16443580645)) (node (node (lf 1171471) (lf 7379454317788934766616) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 7305739390291907379208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 114912724082885) (lf 17248936173)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 7674674278363839266836) (lf 31339772796967) (lf 31339772796967)) (lf 65426915254343) (lf 17248821441)) (node (node (lf 119307280490633) (lf 7379562415175108132908) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 130857453863016) (lf 1548459) (lf 1548459)) (lf 1827019) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 846763051944411276) (lf 109962840309806) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 9002839860469435924516) (lf 4362592287) (lf 4362592287)) (lf 15101321431)) (node (node (lf 92919001391241) (lf 6198817656675055681552) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749927) (lf 10403102742) (lf 15637749927) (lf 15637749927)) (lf 48933166964745) (lf 16577847527)) (node (node (lf 783713206245908614) (lf 109961363914776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1417361) (lf 9002947931467330224136) (lf 1417361) (lf 1417361)) (lf 1513262256791027728) (lf 16443662515)) (node (node (lf 84022336846697872777953286) (lf 100066161770526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 17181212708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076798001593970114710) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 7896107282434980642868) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 7305793459875714990136) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 141302345490649)) (node (node (lf 7453250302387237781643) (lf 95667175669776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7674521149379438624776) (lf 11745468587) (lf 11745468587)) (lf 128107132035271) (lf 7449976939)) (node (node (lf 14026940557) (lf 92369446043676) (lf 14026940557) (lf 14026940557)) (node (lf 64324987412517) (lf 7674593209172499939340) (lf 64324987412517) (lf 64324987412517)) (lf 1089988771796639890) (lf 16577880279)) (node (node (lf 118209782210711) (lf 94569274638376) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 17181376568) (lf 3825639465) (lf 3825639465)) (lf 123709622509781) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 123157516910646) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 8560226106682844512324) (lf 125908377215173) (lf 125908377215173)) (lf 1990891)) (node (node (lf 95118293082253) (lf 116557896908816) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 8707601867903835865096) (lf 11611185293) (lf 11611185293)) (lf 8560262138234951729288) (lf 1067481769849749676)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 17181032462) (lf 134702591025301) (lf 134702591025301)) (lf 119311307415701) (lf 1007731)) (node (node (lf 48929945329673) (lf 8265042157312772997160) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 129756331606096) (lf 833265998702641304) (lf 833265998702641304)) (lf 778333) (lf 3260711))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 112163608428616) (lf 22542605918217) (lf 22542605918217)) (lf 118210990497927) (lf 15906676933)) (node (node (lf 25840603766799) (lf 94568200896536) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 8707691939896383438856) (lf 11745419407) (lf 11745419407)) (lf 121510062301381) (lf 1958121)) (node (node (lf 117108525670533) (lf 7379454321087469649950) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 108861718052886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 103367511432038939215151126) (lf 3260675)) (node (node (lf 972861642219094152) (lf 109962706092076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855787295240175770) (lf 134156257230956) (lf 855787295240175770) (lf 855787295240175770)) (lf 999920077649821850) (lf 3359035)))) (node (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 116559910174766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 9003056033251550101540) (lf 12953575607) (lf 12953575607)) (lf 14967038111)) (node (node (lf 7379382255801213173892) (lf 7379454313390888255504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524453) (lf 16509747227) (lf 12416524453) (lf 12416524453)) (lf 57730333745221) (lf 16577781927)) (node (node (lf 44531361898509) (lf 117657945423896) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581201) (lf 8707908112678497615880) (lf 1581201) (lf 1581201)) (lf 123709085556881) (lf 2007157)) (node (node (lf 118207768879251) (lf 105563719991326) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 118758396592166) (lf 35737953558581) (lf 35737953558581)) (lf 48934106603545) (lf 3358995))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608644) (lf 1474612) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575609) (lf 8560226100085774745656) (lf 12953575609) (lf 12953575609)) (lf 1013431976714764496)) (node (node (lf 42333143965709) (lf 7084369458605781860368) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772016811) (lf 107761266884616) (lf 15772016811) (lf 15772016811)) (lf 128106595147913) (lf 1071986469458493610)) (node (node (lf 82814444134824463330082835) (lf 7822194192156302082076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 7969876222341210996748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 64327403610133) (lf 16577650871)) (node (node (lf 7896026205551489900690) (lf 7527082322370501181480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 127556503011396) (lf 4362543129) (lf 4362543129)) (lf 123709622509721) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 10847144912193109417990) (lf 7896107289032050409536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 7969930297422576746566) (lf 117111747289221) (lf 117111747289221)) (lf 7047258181)) (node (node (lf 112711552835717) (lf 6346382606463792283672) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 7305658325498614562824) (lf 130303739076749) (lf 130303739076749)) (lf 13758980235) (lf 1648378493627318318)) (node (node (lf 99516071190675) (lf 109961632350236) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 1153022669206519822) (lf 134702322458773) (lf 134702322458773)) (lf 9003002018649834406084) (lf 140753999085790)) (node (node (lf 10330573028832560988168) (lf 116559507521576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499763) (lf 17181573200) (lf 499763) (lf 499763)) (lf 778323) (lf 3391789))) (node (node (node (lf 79791760605864921497911300) (lf 6198790635077291409424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 123158724870216) (lf 57727112241161) (lf 57727112241161)) (lf 126457260597382) (lf 15369543845)) (node (node (lf 9961448974183116652550) (lf 95667712540696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 7674728314962298044424) (lf 131403384938639) (lf 131403384938639)) (lf 130305886822541) (lf 1941737)) (node (node (lf 7822122132367603810436) (lf 94568603549726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 135249997512726) (lf 101717107957927) (lf 101717107957927)) (lf 122610110881991) (lf 3482023)) (node (node (lf 972878684850651272) (lf 1409068) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 17181818990) (lf 4362575901) (lf 4362575901)) (lf 6510321693) (lf 3350935))))) (node (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 1302683) (lf 7379508373079091216430) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 7969741127546529169444) (lf 12953559197) (lf 12953559197)) (lf 15101304989)) (node (node (lf 110510650499207) (lf 7822104113566684741648) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940896786378440712) (lf 117661971955796) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 48933166964805) (lf 7449927751)) (node (node (lf 96217938927759) (lf 7084369463003828371480) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433769) (lf 7969885227341442498568) (lf 1433769) (lf 1433769)) (lf 8707854107422429315212) (lf 2105577)) (node (node (lf 1237015) (lf 7895990176750040891422) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9002947939163911618582) (lf 135802102669479) (lf 135802102669479)) (lf 118211661586583) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 122606218043535) (lf 100067638165556) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564855) (lf 1153022670817132582) (lf 1564855) (lf 1564855)) (lf 12986944728738600517712)) (node (node (lf 1138699) (lf 6641602564839673528336) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 6789032397843495747592) (lf 128104447385737) (lf 128104447385737)) (lf 57729796874249) (lf 7047028777)) (node (node (lf 1225023080250851336) (lf 6198817663272125448220) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12148170899) (lf 101164465455116) (lf 12148170899) (lf 12148170899)) (lf 1728595) (lf 134706416615636)) (node (node (lf 118207768879239) (lf 116558836432926) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 108863999754296) (lf 4362543159) (lf 4362543159)) (lf 53332287332425) (lf 3211543))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 105565330604086) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115726917) (lf 1153049060304551992) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 843877)) (node (node (lf 86321394720907) (lf 105562780467216) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 134149546344456) (lf 59926403915789) (lf 59926403915789)) (lf 119310502109321) (lf 15906726093)) (node (node (lf 7748434236364146507923) (lf 7379508363183486566428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 101164599672846) (lf 134702322573477) (lf 134702322573477)) (lf 134704738771155) (lf 7986815033)) (node (node (lf 13745439023113) (lf 7379562412976084877352) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719529) (lf 127556637229126) (lf 106115288719529) (lf 106115288719529)) (lf 123709622395033) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (node (lf 819750800968704134) (lf 117660629778496) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1026937276696404100) (lf 1153040265150922822) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7852564549)) (node (node (lf 7527046286980976582794) (lf 86871619387416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567594852390) (lf 9002758780282980319240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 59928820162573) (lf 1958063)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 127553281785876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003002018649834291348) (lf 2105569)) (node (node (lf 119307280507017) (lf 98967589650476) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 135254426697816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1810643) (lf 3391797)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 10478020865789331144716) (lf 100067235512366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 1153012775078117412) (lf 864795044384964764) (lf 864795044384964764)) (lf 6510338135)) (node (node (lf 110510650499205) (lf 7379400270195359711248) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402149) (lf 117661971955796) (lf 128104447402149) (lf 128104447402149)) (lf 57729796874311) (lf 16577798375)) (node (node (lf 711647915559436422) (lf 109961363914776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1417385) (lf 7969930263337716285448) (lf 1417385) (lf 1417385)) (lf 53331750395921) (lf 1990771)) (node (node (lf 47832447000599) (lf 98966650126366) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 118758262374436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076798002144061571222) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 105565196386356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 8707908129171172032550) (lf 1581121) (lf 1581121)) (lf 1585320401457315920)) (node (node (lf 11476787339) (lf 94567664025616) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 82472499068936) (lf 128105521160329) (lf 128105521160329)) (lf 128106595147973) (lf 15638012073)) (node (node (lf 9731956873) (lf 86871887822876) (lf 9731956873) (lf 9731956873)) (node (lf 1089971177462849682) (lf 127552744914956) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16309199059) (lf 134705476960436)) (node (node (lf 118209782145171) (lf 116558836432926) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 129754720993336) (lf 35737953542185) (lf 35737953542185)) (lf 6510288969) (lf 3391773))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682362613892) (lf 116560447045686) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 9002902928456405270596) (lf 117111747322053) (lf 117111747322053)) (lf 1990885)) (node (node (lf 112711552835723) (lf 109960827043856) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218155) (lf 6789140484234552836104) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 15906676909)) (node (node (lf 46731190542357) (lf 7084369465202851627036) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 118756785979406) (lf 134702859493557) (lf 134702859493557)) (lf 134705007239381) (lf 7047159865)) (node (node (lf 48929945346057) (lf 109962437656616) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973658265) (lf 17181491270) (lf 101716973658265) (lf 101716973658265)) (lf 977398781112287384) (lf 3162407))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035927981531652230) (lf 123158187999296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468229558448218118) (lf 8781695128555888640080) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 15638241477)) (node (node (lf 17043571204107) (lf 8264898033328603856920) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745452199) (lf 7674674271766769500168) (lf 11745452199) (lf 11745452199)) (lf 114912724082829) (lf 1958125)) (node (node (lf 117108257235077) (lf 117658213859356) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 9002839851673342902292) (lf 34638441930791) (lf 34638441930791)) (lf 48934106488855) (lf 3162371)) (node (node (lf 119309428007061) (lf 7527136367765052981292) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 134155988795496) (lf 1564851) (lf 1564851)) (lf 1826971) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 990878240020267148) (lf 112161863598126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 1153022670682914852) (lf 4228309039) (lf 4228309039)) (lf 1843423)) (node (node (lf 110511187435657) (lf 7084261372214724771856) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335497) (lf 12349300792) (lf 101716168335497) (lf 101716168335497)) (lf 57729259986953) (lf 16040911047)) (node (node (lf 783713206178758790) (lf 112160387203096) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953395345) (lf 1153035862943596552) (lf 12953395345) (lf 12953395345)) (lf 14027432137) (lf 16577880275)) (node (node (lf 84023517546404981246148614) (lf 100066161770526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 101166210285606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1777753) (lf 3408145))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 109963242962996) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028284) (lf 8560172056890246201400) (lf 175926223028284) (lf 175926223028284)) (lf 141302345474265)) (node (node (lf 1155085) (lf 7379508356586416799760) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 90169080578056) (lf 11611234443) (lf 11611234443)) (lf 114912455614601) (lf 15906726091)) (node (node (lf 14026940553) (lf 6641602571436743295004) (lf 14026940553) (lf 14026940553)) (node (lf 31339638464533) (lf 7969822179145682452492) (lf 31339638464533) (lf 31339638464533)) (lf 1744981) (lf 16577880247)) (node (node (lf 118209782145159) (lf 7379481348182792060968) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 108864805060676) (lf 3825639449) (lf 3825639449)) (lf 119311441764553) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 7527172407557188288576) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 8707800059272789360708) (lf 117111478853765) (lf 117111478853765)) (lf 133056612319460)) (node (node (lf 112710479126669) (lf 1179664) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218149) (lf 9002749773083725561864) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 83417800140907063963435012) (lf 7822284264148849655836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1153011674090078222) (lf 103915996881045) (lf 103915996881045)) (lf 134704738771093) (lf 1007723)) (node (node (lf 48932092846101) (lf 109962437656616) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495894168) (lf 130855843250256) (lf 864792845495894168) (lf 864792845495894168)) (lf 761939) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 1638472) (lf 57727112241189) (lf 57727112241189)) (lf 127008023044231) (lf 15906676901)) (node (node (lf 25840603750411) (lf 94568200896536) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452263) (lf 9002839845076273135624) (lf 16040452263) (lf 16040452263)) (lf 130306155323589) (lf 17248936145)) (node (node (lf 117110136348821) (lf 92369580261406) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 114359276273686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441748167) (lf 3293443)) (node (node (lf 972878684850667668) (lf 112161729380396) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 135255768875116) (lf 1548349) (lf 1548349)) (lf 1810525) (lf 3391803)))) (node (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 1302559) (lf 1425454) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1153049058962374692) (lf 12953575583) (lf 12953575583)) (lf 1826975)) (node (node (lf 7379454313395251101828) (lf 7527028265980833103888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342749833) (lf 16510050422) (lf 11342749833) (lf 11342749833)) (lf 48933166948361) (lf 15503777959)) (node (node (lf 44531361898505) (lf 1245208) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 9003056017858387312648) (lf 1466419) (lf 1466419)) (lf 14027432081) (lf 64329148440629)) (node (node (lf 87421443301511) (lf 109961766567966) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 127554489745446) (lf 31339772813337) (lf 31339772813337)) (lf 53332287348809) (lf 3490067))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 1153035866164822072) (lf 141300197728441) (lf 141300197728441)) (lf 1153045214564942040)) (node (node (lf 42334217707533) (lf 100065222246416) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053937981860438154) (lf 108860778528776) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 119311039013061) (lf 59930564993069)) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 7969930265536739541004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 64327135043605) (lf 1112522164304265398)) (node (node (lf 7896026202252887867526) (lf 98967321215016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 135253084520516) (lf 3825541145) (lf 3825541145)) (lf 119311441666201) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311429) (lf 8560226107782356140102) (lf 125907840311429) (lf 125907840311429)) (lf 7047258149)) (node (node (lf 112711552966797) (lf 7379400274593406222360) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 7674593206973476683784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 128656552321162) (lf 1958123)) (node (node (lf 117108257235091) (lf 7822320292945868685340) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 7674521155976508391444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8117540287063797563540) (lf 140753999085758)) (node (node (lf 84122774184073) (lf 117659019165736) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 127557845188696) (lf 499755) (lf 499755)) (lf 778315) (lf 3457325))) (node (node (node (lf 79791760605869319544422404) (lf 6346364587667236257808) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 116561923440716) (lf 31338833158153) (lf 31338833158153)) (lf 1035945575462789254) (lf 9003074085041038983332)) (node (node (lf 87420906365067) (lf 6715425574329711493144) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 8560172030501967134728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8707854109071898132676) (lf 17248919761)) (node (node (lf 7822230220957885309074) (lf 6715398556030482104350) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 17181098006) (lf 101717107957911) (lf 101717107957911)) (lf 122610110881943) (lf 3514795)) (node (node (lf 237595) (lf 7896161321232462676012) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 135256305746036) (lf 4094074925) (lf 4094074925)) (lf 6241820701) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p21245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11926b9c4fb09e617d26b8c61b0ec50b3e17882cf1adf02bc15f4d6d83c20f52424c875109219226b5c691095e35a633786b0810702ac09681108103020400080829acf0e1c1364d658036112a66bc1e119ad340e3d787ba901f340c4074d5f8072357a6b1c68b04b501c634980709ac310b430f87609abf13142334d5d903e353c12c4d5b85ee33926acc1f10552028a6abc42d1aab187c1164853800a19e42a9846685b31e343fe88530d510b3616c82cd07e9354e65388189aa30d540c04d4f90721f5a2bfc2db09fa03922bdc57f0af617d26a6ccf71099164e32a87268b2316442f58592997f019c65f4d4b8b723526296858e9a8f1c4c33c86569a8b14ec2254cfb8cf2154c67d478b90721e2a6a1c1e700ae02821cbc69b00b611fa1cac39507de0e5a6a0c0290256345a69fc66d0d611f4e3e9879590d21e52430c27904b2342403f47d5827607241b8825b032e1f543d4c8610f510da6030847c86cb0da41f58364994b019c6524d3d834618742c74d3b82d6182c2b04d398b0211e25b2c3f907f6279a0e0c1c116c207545d541c183a607645b241bd838200340de4d379a6e34e45c8827f175934e61418285171534de5628abb05022ada69acc01172a0cec5b54d3380660922698c4150c22331a397c13f02f51cae397864f0e5534be00780cd19191f7e43287de9a5b1c845354d2b85660baa694c67d04a1152e2a585f49a4f02ac0704d258e261ca2691c7130cf21ca2690c423071d06ee09f81ba9a3f1d9c3214d1d8ffa214a68dc01f058e08e268cc0ab0221345e05580e48c8b058c68b426f8d3a09ba321c6450bca190a3f7c86f0fdd345e30584388437081410d40e38156038a68ac52f0e35344e15b801099fb011c67e4d118d1611ba687c05308e1343619283f49a1700e40be4d098f9e1e0a683c8bb0e422362682c07d0f8f1f1c681c8750f0934063e7884c99ff33dc4124cfd88de01f440bc81710e61e0a563cac70e822b2267dc4c7005e119a38bc6570e2e17d267cc0030f8a21cc3b74813902608f2436c41308691dee3bd886c99ef21cc40b4cf580ae0272679c65d09321122678c3370cbe008c11d4cef827e05f2676c1a30c3a08c2075c61f085a1d8a073c0e7000e03aa643c425190d331e663862a99d71824227850099d3186c39e876099bf080420c818b044533263168cc7886e32c64208843100d08b6103822c96e3185c3b582a388421d8a0c2c57510661ef20bfc17f00120612052c02d0cf60d4c151824e8147029400280a2969f015c0514a958072118a087c00f001a187408747738f0a1dc600187730ee11f0e35d84de89df02b427780e4896b019425a47ab90de1eaa25ac58919610a662158764852b19bc2304071870a0a64136406d808601140238041007e01b45a58b7517320bd46728bc700e21a745e68747174e0a4408ac38504cd01c66728bc719d209bc5d3838d0e8e2f32037c65f047101b608c8043008a010401f806d152a2d145b882f50d3e04542408cad0c3a1094116406d82420114020803f00da2d345cd82f50d3e33946568ce917a60e345d4874717b501b6037806d00e204640228041007e331c34f87c319d20a546758ce5096a2d4214ac69f19d21f0c17a8295096b2d3c3a78b46852b1a7c17a8b51096a0a546648cde99d732b434f8115036a1202674c291070a09b2664ccc904d9339e213875e99cb1a4c14a826a99c715142a685f499c318242824cdf896a3376348847e99b70c941c84cd98072060266bc13f037d33260d488ec998f00fc6648b9d007e331c5cf8cd909021a6c66b4cd9807e331c5cf858919af1d145d04cd580760042669c52d0be933462578cc48f4321d43d0485b90e6216a667c67d00761192666c8750f8d332e389873e9993160c259847a998f12d4662c69108f91f0e2c184b308fd02d610580b485e70bcc17783f48f031f0c3168781108932e600781c28f7332e43dc4cc385ea0ac2660c26f0d321a743b24cbf8d3e11f265ec69d04d932ee09f81b8997321e441d4cb782ea058c0084cb582be05bc00842198c160862659c6090abd32c634d8480995f1a7c2404cad8d3e09ba655c52d0ac91e4e43487928f4721843d1485990d22162654c7130e4d329e43a880e994b1a7c1364ca390b221a4408483190f220c241ac7af10791f7643b87dc90671dec41947f1906a210c3f84813902620e43e64c778c1a31da650c7e910de1ec264fc80f10ea213a64ecc9d0e921d2c5d54c9d975a1d345ef4c9b97622f943a78bee993309dc5c94c978822322a3bec77d0f32049264ac8010f5f21dc3d7422f821608ba3f3c8770fcd324e2cd85290a8532462948574856b0c9415a840907e9323e20581690871323610d821708160602505c4130822282a645c32106ed32260b881fc990f081c0d0822c990b19e42334c838f8a1f3e43987ce8227044c005811490131e0440447e390ca1f8a3f0c8790fc1320609f801098ff081c1174c7d84820ac263dc7ff18f321e43dc47c190861f02423c649109a21cc4234c77840a037c206821a8f6b104c3bfc3fd03fe10dc05d880704261dfc3da4797824a1ebc43b8796843308140b58218887719543288207045a068c0d0873e8873081410c43db88760f6c21c463183fe17f41fe82108c5f080430884150445175631885d50c5d31d61d284110871) (ReplayFast.packedGroup 6 0x15f42bb85f48f971f2c11d4e5185ea020a3c4c7a30f11393e2aa8a949be31a046f84e4d8cde13046e84c85807232126e8c0351ba1385e1478e169c6719bc71942a5854a19c4725c351049d39260338cd09c8b0ce47224e478cd61122722c669047536363358d8c9c871a1c00a812119f9390626d86bc9c7f0c941c947cb8f96056271ec06710dd34263448045023e0b8c03e8d0904b112e634884b90d6138ee09881109c73018c70b4e379c6a21bc325824f049a0d0416582f307ea0e041334e3585a60d2c1244e33895e1192718c69f04d538be16583f49c571a1c0238015024238ac2374e2d8082363c715c81700f538a602c80a099eb079c67a4e099c121122095c055025602ac43b4d7f809e35fa713c67b049d38962f2858e9c47192c1264e21833a051a70fc05703ca028270ec2a7005a016470b4e1b8ce2093270cc5eb0c7938266538e089c2f1a4c33882b584da09ac12782b50499385633e824e9c2719f41264e1185aa0932707c05703ca026a6dbcdb71049383601682489c173334704c84f0d5121d634488749c0f33341d0823a9c0b0164149809a9c07333411d44bd80b612f23e5c7a30f95380601784c9013d37fe0b48da58816183421c4d41804e197c354884f194e3334224823909c20b046a04d4f8d0a09f412c47ed8f0a1e0c66687cf047608e412c825b07fe0ccc15984170f3a1fb41bb4509808a09f46d345038a0617a428448778d16014c3e78d4f04b1209e17e88768aa3327c64d45498aa21522412c0511b49191e01084e50a26209c4128ca719ee191a6fec5b11bf7168448e4d158d3a09aa196c32d1a2937e615e86569aa7354c6c74df78ab611a221fc34f087e0f62679c4e319e537d621383f49be71ebc318437f86fe06fa6d6c04f1b5937260148dc8832b1a5c24040ef81de06526f8cd4d08dd37be2168ded8c3e31fa6f5c165028d326e0108c9a9bd3063c2384de787d20e626f2c68f0d61378e02c8293013d378620384389bbf0c9c0a34ddd91720ecc4624ddb8656051a6ecc6091baf157c6eac5f10a01373630f822a9b9717b431e4dc18526016443c4c858ab632126ddc05b08f535a63468d689b67137405a4d8d89ca1122323c4490c8e11ba6c4c84f0d71327e64f86b89b0f1ae432e8025109e329c22549138b4216c44894d5d8d0611ba67fc69708fd339667f8514993b344440fc81f1ac5326e2728cf2992f0c2c6724c8d818e00423e9c607042d03f607e87d304b121e617b88778d3209aa43ac2e31b120972439c69f08fd14ee0e5853a90df0a446d94861808a2182434c2051919219e3438d5c90cb1a1c36e484b80a6361a421cc9d1935210602f8dcc907300a46e5482980aa3702411c0531b1908460ff821084430804110422584020892109c1ff0425083e0ff820e90170e7464b42238402088a117c429045d1ff624e8dba8fe7202c3f947b790161eda3cdc80b0f351dd642187748ff7210c42047798ffa1de23bbc8390eed1f6e43287da8f3321943cc47e990de1fa23cec8770f391fe643b8822827b21e409e47eb90f21faa3fbc86910511e4643a87908edf21cc3b7471190ce1c42324c84b0c910f9e3fd83e68f3f1fe41f3479d8fee0f9a09ec79d02791dd63cf813c80071dd4001476f8ede000a3bbc77700051de63bc80029b0308146c04dd38d2e11e26c7c04d1b1d358e0298d629a37199468d4d1180a63442676c20719d933c61408cf0828f08240a34215840a085210bc205042d0876102821c8457081c1154231840e08c2114c20704510e36031838c9b3f1a6c6cf407180c601c26bbc05f1aed33a62138ce8995b019c6564dd189f211925a7c293025e2d3a6e7c19900213736149812f013d372e1548dc98266026a6e3c0ff0021368e14b8da286930d241fa4d51827e35426e2c05905260bd41354dc3896211f26e0c2a9025e026a6dfc05b0901351624e8d449b7b04bc6ac4dbb804a35126dcc69708f935d633a8d74856b108c15a47d98ffa1f626d6c27b1b590df61be83f49a0334043544d43805e131c6a14cbd800e04421c6c38d197935366a686a89b6f1dc440c4db58d3a09a26d9c26d04d60df41794d2f8c1a34ba69cc69b1a7136c641e882d90ee20b26a2c65d1a8936be1488da2995f325421843878d3a0e1c665455980ce32ba2a5c5590a9536b63428d7e8d73197435442cf8d720b3a6d5c291070a0f5a6aecd8f05c635726d4c11b00f909be031838d04dd369e00b81d500fd36962b784709b470e146524d6780c2120268ec69d1acd1e3668e878c9b4304ec0e581969b2b07ac6ca45498a9217d26cfc0650b1211fa3eac04f0fa9367630485609b371a446ccc05b08f91b7635a86dc90af21d442b485f90d2217a6cbc00f022d365601580a09b27154c2e74d5f8cde357a6c8c7670c2e19026afc5551abd1fd643c87f507cd360e6c18d8e9b0f15bc6c34d8f8d0e11ba6c3c2790d16361c6c6c3711ac5362e0f6802b013912f634884bd08f936263e980fc8acf077c05045578aae174a2b1c5630bce159a6c3c81f08e136162378d8381fa1e5440d4d818c16085a14dc693053635a62648d688a77009429d813b0896065c40687a590e61e926bfc37104b535d601a8d7486870d341a183f49afb1ad43624d7b8e0e1bd40754d798276065a6bbc2f519c9353e1708110903f353c40f4d7589fa)) (q (ReplayFast.packedGroup 6 0x191a71bc28b1c6d3ce67ad8f5c9e63123c79c40fd809603f2795c6851e553bf61028efc9e2b011478a4f13892a3c4a4f9c01f13e53aa62fc8ea8901f12744074e3d8d3e38f26c1c04d1b0537c62478df09c730a3c71c4d2f800e34ba770c6791dc132463078c90867719a419d4f11808e3cc275fc4271d7d31562968c549d03005c7884e5f88023a02036c01500d9142625485089c5712447154d8d8506397a489c01f1b190dfe0a2837e8aff00d42bf47758b5e244a101c2030ee904f6101813c8e231d543884f0788063c1a728c05f1ca1391e0138e469cdf014c7374f098cf63c22759c1e11d6506ee02b81ba9cff182c73f4e35853a38d272dc0651cb508be103822e9ce7101c10c4df78cf237da709c03b1c250a9e1538e7290e7019c4394d29807634a27aec61f01d6358464386950e7d3d6e20f8eec9e0f18047834f598c32170c31f4f578c0210d464a8f069eab17f420085b10c5620d477d4f538872086c0558cb69ea305d410e463b8c0a146c31d4ee188c218347704f4f8bfe306a79fc6011e7d035606a8eb685471da41514f4d81ae3b5a7a5c60f0bfa18aa7a4c3bd07b506160c282229563089455881269e8f102c10c4f458c2606341114c918b3232427a1c1a1084a0e3a7a0c60d04353cfe05e82129e7b10ac373875e9e770f94208843106da0b921bdc02d053e3ad21bcc37b07c20de26a7c0451a9d37de01c8df69b3713246cd444b804e19ac225433b867608ea78fc6751e3d3ce60298df09a03340412c486780a6219a11cc0270cd608e278cc4c11e31065e3e287a5032d3cde32e84489e6b12ac78c42dd80660b7254dc0371d692a5e54b828515353cce0ef809a85bb19dc16e824c9d6b0b5c75a4e598cf639620c1c55b03051f2e334833b0f951e4e3c987868f8f1f1c6784f1d8cf23c72641cc8304713cc6245846e8e5b154c3964f2f8052027a682cd050471020614281cd01013cb613a807c8aa31a2424c82770aa103f6171868901f9045e00281169e57196413e86a89e5331ec21a4e3180ce38c2793c4a70cbe0a0c72a4f258fbe2012721c4911c85212e24a884a9193073c2b78e74915b12c46a2488f9192223c06088ac9e3b12fc78e4f238d1e1d92790c68719f91b0601b86c09e3f12fc27b8f1d8aa6118272fc0471cbd36160268d8488e3011c238418386ba060a78cc6751e313c6e104820b00213c6627b84649e2f12642a84f13808e09fc7894f1584f23c4e0ec807e9e1f194436a49f39e1e346a49cc8ad127202f44f94db9896636e2788c043038e01e2787c7cd0f1601b2786c6111db935e62b4836b0086071c6bc478d8f1a1ae2785c41508690ad634f806705693c261a9824a9e0f03041094f0582e20f3c0fc4f038d8e1b3432b4f018fde200a77fc6bb0be93bf630580b10be93bee2fe8e809df3145c22984d89def06b40d980109db316442ca852d0ba5211e29685b70abd1b061ae8ed880e701cc09446bf8d821afc4234ef5884a18740da822c9de7194c325872c9de31364268869109013bbe2fe8c1a9ddb18740d1822c9dd710940d882289dd317f460d8ee7906a18aa772c5fd183620d431641258baa0494771c79b10893b8633c8c8508ce3b7e06d821c9dbb089476dc7b90c5531562dc8ece9837100c05d821298173154588848b18bd211e42386a88b3b14a42ce854295ab2b5460d827d18153b6633d82509daf05ac6c04eb788163ada76ac7671da71b9c7664ed18ece18fa75fc73d1d7d3b3e0b5855e9d9b10ac3b14ecb8c0e323a764c0d7042d3b1e3908a789d8b10843b58ec3880a0f342214ec19b3e21cc1c84ebf83520e4a75ec6170c7d3aee2e186429d73186c151433f87fe08cc1da833e9d6f05a410a4eb58cee0932759c38500c632ea758c40508853abe3038b710df636423f2c67704951f063e087e49d5b146c3028d909cfb180c73e4eab82920852754c5a90a853a9e3038ea09d4b180c750426584ca3482751c6cf0d92195a750c5231b213a7e43587529d3b08fc1af4e9b8cea119a131c263071d3a6633c84649d2f1a64134482f8a62051a3dbc7b7105d3a5640488709d27148c68f4e918a5a1632747c25506e93a3629186429d1718542de863e9d1305c41b14e878c32321a742c5a10ba93a0e34d84789d0305341084e7f82ee10e22a3c5470be937863038de08feb0c843fa4e7d8c2a16d431f4e7b8d2609a26ccc69b1b3139e633d824a9cef137c2fa4b81806e092256ec06508f52ace20e83c908852ac63cc87be809f2e04027805300a22ac2027cb8115ba013c5594b81808601140238b809ceb011424a868b00fe205c23841bb83be06ea739c6711ce300b41264c8180ba3202737c68b04b105060a0832e9b2f01746cb81c29cdb197c00c87850f0633343e7806f0476353c1ff82b30f3d01b603f806d01011e7e34280451a9e096c190841705d61f8c3cf4da78cbe1aa26a2c0611b71203e00b8da7101e3512413c05f104d39ae198823a89f700d427d84649cd300cc1264e578cfa395a733c7c704750a9601b82a4856b19f401d82b49ccb00dc33d835d049d398e01a84628f8719f401d8468815b02b43e14e61900210d272fc683092e006432f8e529cbb006c03f4da9802a01046d44e5b8b0612b44394e59853a0d4c1274e578076119a72ac0150d020484729c2d900f915f627684f50aef) (q (ReplayFast.packedGroup 6 0x2f8c5ce8be1158619640228e54a0b70fcc1f683669fc331e47f050598bf6269282bc5fb14c541562d485af1199414e329864b0e4d3d062d489ae9883035c7a04c238c22105431687b90449304620582050caa35bc7c24af19846310413b827d182200b4578505188363c324b9c9730756264a3eac6890fa9413e209901512f9296e2d785a914b541362fd85f915053b7630884151db9412e1b187131f6740447d94b598b4216bc4e94b3796b22bc408d8b369ef3002c7bc503b9e0e325664a90149fd71c8481d4d6d8b4a06348098f44970334cc5c08214873f10641cf467b8cf61ca262ac60b18a90e2e305821a83730c341fa410d821a06e20b3c0d902ce0852186c38b1fd50b366b084071ffe10b430f822d071237bc07582051fd60fd417d830d059a35b410a5019800e406281cc1e504593fce81c8ff2821b003c006810c9d9b186c7664feb828a3ac638c832e9bdb18340b38dec87970f2c7584f97881a3e5a7a8c60b081a03647a84f018c3a3522283cb810a0d2e2e5938d3317150cf61fc833c9bdb036c10b479d8bda37b22cec1510b390e7e3de87ef073d0ffe15983ff0f390e7e190839f1fd50f1e20e83c708850dd61908411205a3c041ba504987660f6a81dc401207640fa823c7330b361d426a5c00f001a0442522c39f06ed1fd620b87f48e2b1c543944a2d8e7a352a514ca45145228b2522c3b307422912822c4b701393f7e1fe8fdea0870ec46578e5ea077055481d4861831a076a0a5c4950d16218209ec14b02793f962138fe4a00f0554390833c94530e9c5144425884a401a7a1c33305910f8e1d9843485f70bec7a141538296054c3bc42ed8ed23f2a174c2ed07c60ba27d3c5171f4d41067808430a07f10042ff815504213d8e20c8f62a07b1ebc1084e158076385281dcca1067940e6004800d013540de0738b3290af215c361425f879e097a81ac363006e0d82072c00b000a03926f1c0291bc540ce22e81791965141e30485070be21592734c40b1cd140c680f802d06bd39a60b48e691d6d2ba613d8ae8a05f0aec0668db2a05b1044218502b8ce219b41b250299c26140a813c6550ca21cfa812c5b70a5a21c62278cb28fe71fcc43850238c361d92810c40b1ed605dc734501f86be4044126501d8a5a16dc304844f0ab9406e0d881ab0021097e192825e99a700c40198364957318246694ab7958a2ae413b8ab6a03300140884edf8c1a102c76f50178a6617d280ac3fb086d3d861298f60a0271ef43d581da9cd34044734835ea0230d7c33d836284c7109413142e59f260fd2091c12305921f8c1724fdd82da3f720dcc05d0371403e15982c8a01b1084805c7691d853fb61928fec85cb09d417250098c1213fa803c61d036a08c2571c7330a52166c0c985748ee71dcc03f4adb9ade0fd2566cadb159a0a045714ffb9ff634541c946c78dbe1b1a7fbc4050ed2110a791c5e50abd2e5e7fb8abb172e09f45d6468d8d1a3c8a0c2c6130309400e2ff9002a00b17fc1fe9003829e0842800c1a504c93ffe20f84429ffb12245824ffb864a0e3a7bbc0571eed3fe6116805d18fd2a5e204817301b20852549ca9715253fde7fb827b04f22b127fbcb9f050a2ae27facc2715d209fc60742438812090c0b9835e968b017c0318b449fe7015c0df4ff19d2e36d43af4fef80b209b2131c1b104c53fb60da83929fd7062c1bb4fe98dae0baa7f3c85b10a93dae3058f6a9983187c2168cc09fcb1cf43b24fe387ea187c0574fe18ffe0f6a720c3df08611b1e3638e409fbf3ebc79f4fdd84820d927edc69d1ed91e5e05e87969e871b7c6b7425f84be3d0a7ecc3fd1e7d1b6642d86d89faf1b5c3988f6c9d1f10b430f8e8e9fab07a41164fd3834e11d42c84fd18bce17c42834fcf82e20c9c7e14fcd87760f6a7e5c6e701d53f262fb8c8e9b9f067c6e74fc780aa027a7cbc0df1f2d3f1640084368efb1df43df4fc3833220ba7e0c43118f6088a1f2c7eb0fc209541d183e49a7716e42968d3a9f7f106c1124fa182163e8276fc1731dbd3d9607a841b1ec93a3e7de8eb687cb3a3c1f282e49f7b31fc0558f7c9f331af416f85e91f313eee20486cf048a0b7a7dcc06304d53ede30f8c869f6b04840ee40af98fe02bc7be4fb38e4e0d8a7d8c16102e600427d7cc95086d3eb63048f729f5731ec21b4fa9882a0ef47948f449f4f113c2814fa598f608926f6c4dd1ef93306660805f1bd93e8e1f983ed06c13e8608480108e370574008432986521c6a7cfc36106c63e7601b824c9f370c9c0084f99868a08727cbc60d04393e5605880ab0a013da639d8f689f27136c26e82be9f232f4c5c6827717353e3e6fc83f49f1b00cc70d4f8b8066349a68ec05f1a393e2602f826c9f0f32541ed4f8586520fd233fc7250cfd193e327864b0e7d3d767ae83669f0721643e44f8187ea0ae432b4f7f9e52337a7bec22d18fe01740884e2f88120d047174f7b806a11a27bcc00f037d3dde02a8dcc9b7f13646df84ce9eeb01641334f73889e13fa7b8c44f0b8a158a7b7c34107e93db630f842d0ec93dae0bb821c9ed31cdc32b4f538c163d4a7b3c2b91c813b3e2e28ece9ecb184c11246e98dd23902708c0331c2139fe2058e7e9ec7064c30982229ec31b5c1734f5f87720f6a7aec3f305bd1b9620584388dc31b8437286569cab129c72a4647890a) (ReplayFast.packedGroup 6 0x9ec8509023014200446f58d9f03ca2b745d350a1972e3964853502380b62e9c05290a69b87016c6e14cfd823e33f270bc0371c2d364e14482b48af70a7c850449f83d212fc78e8d9309ea13b42bd4487893e2afc2438abc893f127c24a8bb699b3155466c4faf80a237c268ac02f08c50e4e68a839304cd3cb600c804300fd0c0e3958d230abd0c061808303013d052e0ec814a9beb0114796411585ea0452680c2e3009634026c1c1331ab132361ff880098f70aa484d4c6b882a0ff42fe8faf04250ec61d88c7a98b710848114c5387e60fb41af4b438152360a064c0c91be92cfe0688c8c967b2d0c6298b3f09c62cf2629c4e709d2314a5a1cc6b1686139462d4e9d82d23a72870c1490c6115ce2b98bc4a1bf0ff47fa4df39be620f286ec61d020d436e30b875ca1b3109c3b150d1883a434286bc5b11ff943565d08bfb05c62d4a869c403200543461e08e3e968316847744afb891e129c57d4b35966a09dc5a04ffda17a3bea083c1071ff9433e2098436a19b426441050cb8b4231b23bec77d044943260838dee98f73efc63d8f0aa18f17f41fe902ca18b125c57e50c3996210d23dcc7b90c513bb61e08442986f16c48434af3829a076a3dbc7010dde03aa2a1d03f0f6e150a575caeb186e2bca1b1c40506c53b262168eec986b18347644aeb95d6125c2508c34a183122c5624311880a0f3418b8ec307de0c4480f50bf885a3df21b1c32507820d8a85ec8350ba942ee37d80eaa173143c3164d1f8a42347a5bcc56d16f142de30a858c8c7f1864303863ea16b179421c50b38c3617d2409c027102540265dd8bc509162b0a576c61108322bb27fec42918fd14fe2508ffc889b17c480443818a7e11321bec38106f942c602c8d94a15f010408f84a700f937a63e78cf71bd2096a682c04700323412856c0a90236360a791c52d1e463a42855c4071ea542a63398d248893198c2244571a1522f7c5e8848f178915b62b68b750ae22f322b6c56f0ada2df267cc13b19f142a68548bd309262f0a854c4a3091a2f1a31ec6030c79429e7258d9c9e67015c79950a584fa011468050a385c2353a850c4b7026e304a323c04d023a191a84fc04d1ab911260108448a13b011c00b81d300fd392e01b8e4aa13704dc05150998fb209726b2c043039a3972687c01b19e511b640b846c8ee319742508d64831306243b8481f903e343a84bc03305aa42560968d16830700ec0c15093802a048403e444989d2112272ec4a11cb942462c18adc851b0164016828d013d11be203821482830d140a04001890a138c331846f00021122362c6b5058e1b126eac6091baa1592680c6851a012e2655b828304fa2e22816c4150c223322602c42318093fd61d3902c98cf186420f822c902719ac409456780ae00ac2b34b1b96363fd4633849118d93fd624a84a518c52c6e58d8b17091a2c3256ccff504f209cc56c4f8d81ae140a150c2a11f193cb600c8f2c9f1b0b547c64d0f8d16343a847cfaf0c6142362f885e90ab93cbe6048f2ea11718242ae481390261132844cb8d18e20ce461f5087831610646034e89864a0f1474450858852187c6f7822d03323e82841c435196217523afc42b0ebd1a463488478a10341ac74243e387f20f8a83fc60f0b4218aa83ec40104212b8e3098ae29d9f182c7674f1380323c4a697c2051a5d41de1fe90769bc704cc6f14fdd879e3f727ffc4071ffd3f0e0af8fc28dd30af43744f598c063d6219dc02306753bee2008efaa0f700645c647ed80461fb23cfc27d0f3d39b613e8e6c9b6f01446db4ec180ca3b02839c3fd20e541e62018212a0ef100c4f85075801600140745073995e084a6cfc15d1b3d414607a90509f7f10547a24c3b81ea3efa604c00b000a0382576cc090c5925ce253889c89fb13f44b94aeb95d612245764c37986e122c61d4f5d9eba118a838c5f10bd21582837c40304210d861f783e906c141b62ea906b99620f6a834c4d308a2195a833c5fd112541962fe8960864f00241938165203d3dae2058f6a9bd714c46f5506383b223b2830c3fd04253e7e774892c99a7334c68b4d9f8a66367a36acccf08c22a5433c83648b2719cc2c986d48e4f3e7c32987269f8f19b433883609f0317e45354f7b98f640527b7c14f03b53d7601d8f5c935b16842d489ac9eaf100c7ab4f0f881605cc01a82149db72b047854e21830e301a6fac0d3002137ae1938dea9b3f0c9c71049658c963c3a2a7c5fd0bf625922a3c54f0a8d31a67b6842d1b3e08b262ec4091f0130b62fe85f912d930965ef8b9d04f62eaa38dc0310e352c3e62e8c69092e2c3a33ac67508c125ce33a8f7a92e325cc1dd83a712e12c8e0b6803c95830ff41fd893e954b2c8c5528ac1165524862d889209583046c5604c19815209dc07e4aa5823a047c5524c1380b600b404f4c098f72088a591cb4d164604845544c078c223b6c1114c059ed21d92490c5a10b522482570c02d1f8d2b4e1a58f6e959f0c946fa49e98c9e32a24a7c9e9117a3ba44a74acd95a62b84567827705062b32570cad3050a09ec5664acf959e09f46024ad395a62b84139827f15992b86612827515e52b4e6098c0904f22b4a568cc1915a209dc1418ae095a32b4413e8c069833306458c82751859417e2d885af11d941762c2822c9ebb102401a80391eb939565968bdf17a2)))) (q (q (ReplayFast.packedGroup 6 0xd3e25885b90edd0d1e1428ac88003138c35a86810cba0d1c000885710310d1e35a86d910190a4e6e08bfb17660a4c1408b93005a0dec5fb80ef098e13345df8bdb09c61d2c5ff8e651c4e0d641a38b69206200941608cf3194635f2077c74f17cd01265df865d17ce09c43518483153e1d3c3a48c0317662ffc0528b93004e09dc5d08dc516a6410c25b8da3194a38f45ed8b7d06d60d3c21f80490e5607140f5853716d2112c29d813b101a204440a85a10ef21e943fb80ef0a29410e35190429b8b371434f90438e16133a81dc70b1805408e15490138e9e2eca804c88116d13e0e0ea81cf16d222045be4875800a11ea319c22b0452179443a45cb8bea15dc31985ca9df7002400281be965300b471446c589ce199468d8f830d8920d677d88351651277e30789dea0070ff46634fa587663b52516c61b14593e361fe87ff100231e43d7862f039608427c3c51f1f190dd61fc837487cb105c1f24b918c122e42280c60d0a010ec61fc83b0870300941c04d65850a35926bec6591af914fe24c853e945b06a45164f3380563cca5b1c61d16c52d7e2158b5e852f0a5c8584f67891e427a336c66d1a493cee3658f669cdb011473643dd87ba3cea1bac39d06e93d7633a8f5c98d3187c6344f738c362cbc3b04f5382d63e5a6aac41520292e666aa8b991bdd3cfe7de8ed69dab430c3154ebd83262dfa64ccc9917413a561fe84150c22431c21b811d1f4939de1fe908e9cc30e6c1ed4e5587f632c270ec4011e7d1d8e30b87628a6b14d473b47978f2e3f620f4c1e907ad163e0f281f10b1d38567f587af07c23982704c5bd1d25381e3b38d609c07185c76a4d9d8ece18ea38fc5a90e3d16ae2d5871e9b0f1d4474a83da9ad716142e84c3b9d2a1d4a5cfc61118752e4628b8f72971312647044487890e402255bcb89156e2e7c13a8b90970b184c0c6822296db10048214ac7958e0f6a522c32114892d7e3738764955b3e846f741cd839a2ad45c281d316bd07366b58aad039a2db26b5c1c9038e2bba645c19307421ccc20c8c8a84cb0c941324d698c0202f48394ce5882640ea658c4151f5630ea657c59f0a221752641c5fb0a1e40b25f6c18d0b46301a5f5c61f217d2f2e3368ca8824f3b8c0934bc98b4618aa5ccc0ff19012dd663f8ff91ea52d9e307871e96c714cc0d6858e965f1ce439a86569653168c7a54ac7996218aa562c6170ed610843b04aaf98f218ba3aec61b0eb9088e20a9013044527561fe83bd195e400a2ffc6071d79150e2ff81550a8523be1c28f749147006413a80451906096a38cc68f0e32195a44ac09301160042440c0ab0062320243ecc7f10eb0fa410d48559f0e306a3c7c0230d52361c42781511c051e260e38f2c8edf018423d411f97b62d4c08f8ac88e3f17e4315450188a6036c280451d8c0a147432046678cce08e411d871f0d7d17ce34c82f706fa09a22d9c65d0d0213a470444f1959e1cfa23bc685008a09fc00c847704b613c41d6807e89e3197c703878488ef011432f827f00321f443eb8ccd0f1608ec1db807e85b70b6c84a4329808a39b46fa42b5891e339484f40fd999e137427684f309c2384c1608e571c2a03f42aa876f01fa1e3c66784ed09e6384c85082b506522f0c5948abf178e0484253831511390ca672b8553199e136c26e84ed09e617b42f88e150cfa34e484883291bd6195c66a847700c208ac09c8aa510fa227444a88a3031a2ddc55784a716f50ad607e90a11cae154c15a909103d22f1c5e5874b174d0ad670a8e5701fa07143c78555199e137427684f30a6e0cc46f58cd5056a01842d942b597862ca455f8b6316ea0054090813b02b21e2474040fd8be2333c72b8e1501fa0ad4644817106a6367215ac67d056a35ac5e280fd157e13c466784f3165213b45e18121094a23b44408875027235dc5cc44f183aa07645b18e4b174d0ad607e8ccf09ba13b427985f30076395c70a867d09e2392c0b8816519aa0ad45e28abf0ae2429c8318ba6856b333c27684f30be60ad40308b970b6704e455288a089e303f42f68e57199e13b431e84db09e213cc2f985f10076385433e8d9d06a61c8c644865710aa0ad434b8b971caa417c4ea85b311dd215655f8571214e070447640fd999e13742f88e571c2a00ec33e80fd158a02840088deb1b3e079456e8855174d2b16811805b10ab2f143a78bc681fb333c27684f30be600ec7098d9b1c3a2f0c5948b9910ea438c02a80fd023a2d2a07ec5f31b3638745cc84f3165201545a580a901fa35a45e4478f999e137427684f309c2395c70982c11c2a155442a876f9a8637ac66a803f00b601545e18b2916c62dd45a5801d027602a408e80c50ede1e3a42ace570aaa154c66784db09ba13b427884f30be617c42708e130582385401d867d2142429c69c82b521220ca46f5865719aa1a5c01f806102722a9442a8ac715892156872827d17de2fb45f58b5116ce2cbc5bd86611afa02a400e813b0ede2152872cb9f1736129c46550a797862ca455f8bc7050a048413e84a7174e2e6471b805f0272232a850cd6b0e0e2f3a43ac253199e13b427985f10076395c7098e150cfa429c43a90a11ad62afc13c8ba7054a39646ce4875a1c600fc02b902300b601545e18b2916ea2f1c5a5811d06e202a437a88751791438e18a809ea14f094c26e85f10d46) (q (ReplayFast.packedGroup 6 0x2b24022843d000e001401a8b31093e2ffc19d87c50f9a1f3c3c582591bea36a4170811902222d4a24fc43d006a2cc40778b93066e2fc413b813503962b24022809f16d22a7c16c90930f122f6c24f8b7c85b30cdc5f8865f05b110f60778b93066e2fc413b813503962b240228b690046027c54e8aa1087a2cc42558bff0cf2154c23384ad097e2f345ed8e430a7639b484944ab866e2fc413b865f09562da221ec0ef17260cdc5f88277026a072c564865f16d210f45ff84ab9c160cea21ec33717e209dc5b48023013e19e42a9846908ce13e42568bdb179a0e0e095853b16a5072e5b48023013e00bc2638cfb055236f40f88d430142360c5ff8b5316fa00fc598833b015233e209ac0ef1726027c19b8bf101ca2b2401782a902ad0396241833717e209dc129809f008a125c2538bcd17b603940038005006a36e459880fd0f8a1f3c12c82e11c76435207ec09f16d20cec68d8bff1e3e2fda072c09f153e3cd45fb80fd05820b1c5988dd109f204d43258e6301ca13bc2a6857708fd03f679a8bf7066e2fc413b8b690046094c03787c50f921f3c42c82590df62fec86a8d7d0db21384325846481df027c19b8bf116d22a7c01d867d053a38441268b310582007407784831cae333c2a684e102ae2b2413e8497179a03f42bb876f16a6424408d80a916fa3a043c980c482af120c0f880a12136016c5ed848f179903be01d829d0cfa093404f833717e203bc13e815681df00ec33e829d049a2a7c1278e2f087a38445988e5917fe027c19b8bf116d203bc0abcac9098e0c546ac40ef8cb603bc16c806c81df07140e383d707062df204fc33717e22f9c0778bb303960cdc5f88157179a03bc5d9877917ce027c5648b69002e2a74550865f050612ac5d080450a121fb43c28783030e33343e781f50476096c198836b07a6110460144ab866e2fc404f8ac90506197c0ab8bcd01de2ecc3bc8b6917ce075425480171b5e0a445be81f511da38c402184ab05ea1e7e08f8e528ef31a143408ba117f6019c1bac29110f103be19b80ef17e1055e5f3833717e2404c19b8bf116d22f9c04f8ac902ae072e5c9803b1cb21baa0abc39b008e1a0c23581d50952005c54e8aa10cbe0a0c03f87850f06300c6668cf7088208ec2388825066215b43f68ba105220e141e8409f97ce0cdc5f88b69005e1de45c9865f0f3e027c5e686830e9e2ecc60182a90faa110440c881d10421e8466687a90fb20dd40ab8b7d03ca36ac1eb8ba106d609dc6b14157804604ec02881cb0ade36846db836b014e0f5c1e88097066208f40ab82c1017208340708b3086eb2f9c3bc8b930f3e027c5e6833717e21d3c5d982a90faa20743d488190f42300c220874917fe19e45b48023005e387c2338b7d0ada164429b813b00a2072c6d08a5d13a6056413b83748fab0cdc5f88683005e20945be8e1f1c1e130c09787cb97b63d9c5a9409f97ce1de404f8b928d2f32fc5d0409f866e2fc401784b100b61d3c5d982a9013e370c08c812f026632fc34b8b5316622e8460c8bfa8f3f00bc19b8bf10906124c2518bcd17b6016c09b9023013d1de619b8bf117ce404c05286eb8e922ffa36cc4ab06d11b1665f8bcc8aff38b45fd453b892233f227dcb531b362f3426486f517f62f6c2468d8f1036217c27d8b31023a2d0c46590d500b2325a27dcbfb1aea378c5fb90d510c910fe3848b5300d62f6c08f84a5087e01ee020807b0f0633dc6888e2d1742356c5fd44c596a6010403580670e122f342b6811f092a11b403d44b9800a01ac5f38b5305422cc408d84b90b2215b44448709027112e61508eb508d612bc71987091cae03f467043378e0e300a162c70917b5043e1618ac904ea043c2488119025a37d47908b310f0a2fec66686eb1a362fda155c2c3159209d400c866f000a01740308b7d179a23245f384c51abe214c2338b6917fe14dc0e3813b0f95043e0958bf105862b2413a810f05562ecc1628483092212945e68be719ba35146af85830ad22fec5b487d516f90b160958bf105862b2408782ab17660b1413a8019008a01fc3c28783199a33dc7228bff066e2da464284af1a222f3219bc12b17e2043c1558bb305862b2400c804504ea0b1403f8785199a0cdc11d86650dfa2fda21fccd117990b160ec81d317ce357c5b4410f82562fc41618ac904ea006408784c517ce0b14022843f0f06424c03f8f83166110fe0958bf105862b2408784af179a0b1467b8d10869f1bd45fd410f82562fc41618ac904ea0b1400c80450cde2a7c44e8121166200d405584fb08ce119400884f30a6217d40878cdd179a21dc3c187c500fe3e0c5f38d5f0aa62da4194c33b17fd0b163378491094a2f3425c8be68587015409782ad1c0104ae1948b31006a04b41618ac900aa04ac24184a3013e2f9c1548cfb096e2eca095c055025a00d413b86850cbe1aa4427884d199a1f3c0958bcd0962027c04e82a9176633c46bf843e85870ca4598812d015615fc5fb82770cbe03b454e8aa10032129c79590a5109e21341708ccd0f9e01bc11d82c505861e7c7988bcd00c23462194c0ed153a2a841a78ac9008a129c0908f2706510d3e1a78277179a014c32f8df117f61be4601451599f612de3a58bfe869f00bc097805504ee22b42588bfb013e027436282a917ee2ecc74d834f01dd10fe5b481df16f9) (ReplayFast.packedGroup 6 0x89c086409f8032005c01d8bf11abe027c5f340818032005c01d8bf11abe2f9c33780391c6611945e684c117b602045d08275013f23243458b7d0a762d4c02e810e8103005c01d8bf11abe2f9c01c8e33179a37dc5ff803f176600640388b7d039e35dc262843e807f19a400c8f13067209fc733403b802e007c01f8df717fe00ec25f8134807700fc01d801f0d4601ac00b8bdb09ae04ec2aa87c3172500fe01f8ba100762f3400f848300d6005c22880fd17b604ec5c9809f022a017c0318bb316a6047c5be8f67102e020209dc03f174200ec5e686830506006429d8b5300be027a07ec01f0906005c25f84f909ee2f9c5988bf701fa2e4c14189f3038a073c0c48b7c81fb13d427c801f097e1144227803f174201ac00b8039013e0454006806303f621a40be403f803e00fc228813b002e03f40a18b9281fb03f43c5885104fa1a1400f84831b4d00fe13e801f002e37dc5ff874917ce155425684bf0f862f345ed803f172503f6022827d003e120c035801702ae2e4c00c8df500fe07140c184bf17ce073c5be80fd031304fc01c844f09f213d44348cee83072f6c095811e82af04ec00b867d02870a74725413b84fa007c2418017176611dc5c9814302762cc416a86c1096d050e00b87830f9e36b43a58b7d17fe04fc6fb86c118ee060a09dc015008a120c8498f1517b612fc5f341158516392a04fc01700722a7c04f828505062ecc71b8b92813f00ec5e68683003e027c5fd82f710f20dd41448bb317261d3c00c8be7097e2f6c29d8b531b1a04640908d191661027e01d8bcd0d0601ac00f84830d46005c01c8a9f013e2f9c26b874f17660a4471b8b93022a2cc409d8b7d039e209440b8f2c8277005c01c813f1d660e1413382e11f4242b45a94115813e2f9c00b84f901fb37dc375409f808e007c00b8555097e2f6c6f88e430cb22cc427e8bf68077007c2568be7002e1d3c3a48bb317fe0d542ad872a803f005c6428bff0e96005c6428bff003e2e4c72b85550269007e5d9801f00760a445d0403b9766005c6428bff026a007c1548ac9008a1a1404f803b002e00e454f81ef0aaa2a5474d8bf7022a03f427c84ed09ea050c09f8b310b962df468d89f3179a37a43e2409f803e005c54f82a9159212a424b84a717ce2f345ed81ef0aaa03f454a814309da13d42e5401f803e2b2404f8ba10276125c362413b8076275a04fc017190a2ffc04f81ef0269027e00b8c8517fe027c09ac74917cd027e04f801f1592005c01c8a9f0aaa2a54233864b026a125c2538bcd17b615f423f4135802e00e42aa8e9b17ee2a5400f8ac9008a1a1401d8a9f11da045407e84f909da13d40a18b310b96346c5e687c51bd204fc5be41159592011434280190076005c6428bff0cb62f6c095879e813f007c564803b002e00e4006809f179a01840328b7d022a2f9c2aa8cd901fa2a540be834d17b6047c6208972822b12a40e788ec81fb00e42aa8cd9152a05f41a684f909ea086a04fc00d008a1a1400c803b002e32145ff865b092e23b401f8bdb013e2d4c02e8b7d039e37a45f387c51cd6336204fc8670df62fea01fc68500320e0a00fc03b002e00e414b8e1f1b2a07ac5d08b7d007e015402d80a316a62f3484d813317b62cc42478f670152007c47688190312327201dc01704e200ec5d9809f17260a0c13b8ac9052e2e8204fc67d1c9500ee138801700720a14140827b15922e4c5d08b290cfa395c0b8824e802f0cdc5f8809f002e2ecc07e803b04e20a14140827b15922e4c5d0802f19f62ca433e8e57049a093c02c82d306023a247ba403b802e2ecc19b8bf1096e03f401d8bcd002e2ecc04f833717e22da467d85531592395c24b909d0f8e2e4a07ec03b179a005c5d9809f066e2fc45b48483098e2b241428047213a1e0c67b8d5c81df1be45fd403b802e2ecc04f833717e212b401d8b931cae154c25b40e5a1222df201dc09f002e2ecc19b8bf100761454564403b8076005c5d9833717e203bc5d080e508ed03be04f84ad197d00ee00b8bb3013e0cdc5f88b69153e1a0c3428681179a2e845fd84ad1b26396c4398dc105ee2e4c5be8569159232b46788043038e04ec1b58196802f0cdc5f8801700471a0c3bc8bcc802f027c19b8bf116d22a7c0778ba1052204545648023002e2e4c01d867d1c6a364c71b8e11049a2f3402f806316620b2c24b8b5316fa17cc08d81c70afd008e04f80ef17420a4408a8ac9066e2fc432f828301fa2cc409a887917f6055c01184ad097e2f345ed80471be1055e19b8bf1013e0a4408a8ac905062da40e584a70f4e2f6c66684f906763c745ff402381de2e84148809f022a2b2409a887917f60cdc5f8828301fa2cc46ba8bf70d6a197c5b480231b4e213c6668849067608ec3878bff066219e43964135866e2fc41418b690046027c02f806700c62d4c5e68b7d092e14ec3c48bdb0f0a12fc66688530651045601784c703e238a207ec0ef17420a4404f8b69026a2ffc67d8ac901fa0b643c48da916fa2d4c5a2811481fb0cdc5f88b690396129c3d38bdb199a03f209ac0ef17420a4404f833717e22da419d87c50f4a04d40e58ac9005e055a0e5c4830522125c5e68daf194a21cc6bc8b7c826b2da419d87cd0f1603bc5d081cb15921e240368c0316fa07142208daa81df0cdc5f88b6901de2e4c13b81350396))) (q (ReplayFast.packedGroup 6 0x2d4c2718f670c8e20645988ca705aa34cc1c0835116d100060108015177e0cdc5f8801917260a0c56480491b8212ec2668bfb179a00045ed40198042017c1388015177e0cdc5f8865d153e007c43c8bfb0d6a38dc0198b31089213a400c405f866e2fc45d98293068d007e138833717e200545df8a9f0016001402f805900ce2d4c5648bcd050a2ecc71a807b05aa0b2c59885f3003e112203dce35049209341a0864b0c9a0bcc13482bf06f901c633b82d71d6a092c003800506960d0443782f30ca20afc1be826680bb00545df833717e21974037909705b639745c980310f1e2da2010d03b004100ee19b803b17e100860108c0280771a1434b402180422b2400a8bbf066e2fc400d805d194e3cdc5ed84e5166233cc5fb807109c21dc432e807b17f61a0435488510f1642bc5a9803b212e2e4a01dcccd002a2efc19b8bf10cba08ec390803b17fd01c619b8bf104e201c203dc015177e0084564801b00ba329c19b8bf117b633cc3768bf680e30a0c16e8b9280bb0084564833717e200545df881900ba09f43528ba1197e3c445e6406f808a010c5d08daf16f9017602e8c0280470cdc0118bf080bb213c00a8bbf066e2fc432e86a90d0203ba01fc639180500ee6538ccd1c8e112c11c84e10a6e0b042c94021802a2efc19b8bf100762e846e08bfb007e378c59880210b66015e5fb80558e02300a01fc03f179a00ec5d0833717e200545df827100ae2e4c1408bb31bc62cc402e8be703e236f484d805480bb00ec5d0833717e2015c5c9828117660a5c5b48dc117f600fc5e68683002a2efc3fe880d19ee20946c78b7d16a607945a74057807e2f3401d8ba1051a00b400a8bbf1bc6210409b8b3100ab2d4c3238bda807f1a5c01dc33717e200ec5c9802d007e09c413d8bb3014a2ffc02a8bcd00b602840f8813480ab00545df803b17260cdc5f8803f06f62fdc02a8b310892203467b8271005a09ec5d98e1f16fa1a144128be71ab236f409b87ca80ab00ec5c9833717e200fc13d8bb3014a2ffc6c18134807f00ec5c9803f009b0dec5fb403f80762e4c19b8bf10d0a00545df865d0d52213c6538449166200fc5e6829f0266304a01fc015177e0cdc5f886850cba1aa44268cf700a6357201dc33717e21a1400a8bbf04ee362419b8bf104ee00545df8027199a01bc32e823b194e112c79b868500d600ec5fb8cf30d7e13a43338bdb0a560c8c38881370f3604a4467403b866e2fc413b8685002a2efc32e86ef0e062fec5ed85511a022cc46a08b52803f354c5fd40199022216436140179b822fea00ac0151592007c5f8801705362e8200bc017003e2fc46af8be7002a2b242648019179a094c029868b0076159c5be856d05861bd427d90d5213607ac2398bb310420dc484c403b803e2fc400a82ad1591007e00c8bcd002a2b2400b801f090600ec5c9803f00ba206c3ca805516a6013403d805703be3ccc6e48119166202a407d821f037632ec2b4836b00e22e8413b881e80e300645e68683003e120c02a8b53002a2b2401f801700f63ccc08c84c317b6015c01d8b9303be372459880a91b0a0b84026865f1b8223bc038407b802a2b2400f84c317b600645e6805516a6131c5f385910ada02045d0807b0232025c48e85b10569020600c80151592007c2638be70ada2df402e88210fb200fc01d8b9309062f3400b82771b5a207c3a48bb306d62ffc0f5835507a901ee00c8bcd00aa2d4c026803b17260054564801f09862f6c32f8017007238146e081eb00e32fec1498df080ab00ec5c98019179a0054564801f09862f6c01f865f002e00e402a812b025e2e8404d8f331b8207ac5be8bfb05263eba02ec03f002a2b2400f84c317b6131c5f3848300322f343418017104a3d9c5be8b53025e3cca01fc0151592007c263902317cd00ee00f80151592005c01d8bff0ab637dc360835d1cca31dc04c817e8077007c00a8ac9098e04d200cc0151592366c258801f17e1005601d8bf1007e2df400a8bcd00ca334200ac01700762fc400c8b93054a2ecc54f8039007e2df471c8ba104f2011409f8d5f17ce07640a48a9d154212540388b5300ba22046408b31014e02c400a806d0ee6052c73a87850f0615a42b587910f9e358c1b5836f06da070c10182270a96395c3e184c109c22f6c09080c3018a100c15983e680e300645c9803b17e22a7c00b8039007e2df471c8ba10d160a945d9827905421c245988bdb002a14ea01fc01700762fc46af8be700322e4c1528bb303b201ac54f818703f600fc5e6884b1742385c147805f097100fe00b803b17e2357c00c8b93054a2f9c5d984af190a1d345ff401980762fc401f8bcd095e39245d080190556331200ccb5300762fc4162801700762fc401f8bcd1c922e8413a80191abe2f9c2528d09069d00fe00c801700762fc46af8be700d6125401f827504fe2e845d98d7700e22d4c3848b7d023e073c262807a807f005c01d8bf11abe2f9c24a804708d6006401f8b7d0ada073c236807e807f027c5d0801700762fc46af8be7092a0204270806b00e22ecc789803f0f0e2ffc3fb8c8509822f6c6bb811f0a25027e00b803b17e2357c5f38495010200643378039153e23243458b7d013e2f6c72684c11e3213b4598846717ee152c3328d1b058e27cc3e288a31a0a07143e7836b0232046c7378b5305c2) (q (ReplayFast.packedGroup 6 0x42165c71d02920cf2162c72102a20cf2161c3a71ad10af619083a11fd5007e0cc815b003d0ad65cf8c79107618442fd90b8855b11742b142ab8b8618f2154c4530a05059e2068166854b37b484242a18ed23b4a14ec61113510a6e3bb8648852f340c7774293850a2ba2129c6110f022e7a110c16903ed04ae09582210e621efc63c90db0fc61ffc36b8252825710541d2818b04421efc3de8c790fc61fbc3ff812a85230af435e4141840a103406f8f9707ea050416f428f828e0042146c4570ac50a2e20a8413130d0a26267869b1b7d09fe7318a950fa509e636880df1f4d099e20b8a4484b7111427542539c820baa127c44f0ba241c2126cf8509e109262fe896e84730e947bf42319d2a31aa0dfc39f19bd01f61de807c828b05140df4229877a3b5208fcdef0c3e10b4103876906260a8c7ff82cd1f960bec1a1811e837f018c0df422782262d5210dc2491cf20052101c609019211746eb41d58d3607520eccb2f02f9075624084b500c237320e9c4131fbd073e3b48ce88397187477b8230838f14b4227887109a205bc0af84750022032426e8cea83772b3418a8e1281b70fe47fa40cd819a036c00840e58c1606cc77b8cb701c9065e6e6809f00c202c47d08110831310b45cc414b84323b5c1f583e901a2031c0a5406f8a2e01ba0c1c1691b3e3adc59f81a7010a07d20bec61b0a5a10b477b8f6d04623c042ca85b71a8905ee216873d1fd905de39e8b5e82af14cc0d681611bbd053e0cd81a5167d052e7e1813b1b9e08a20a1c6330277040c6e3413582063baa095c3dd06ed047e216861f063a3ef4237411584aa0de2087c4db0cad04366f78d4518d103f665a801108ba157a07dc58d0d360da2077c42d16e9039622b8846818b06d439e8f0081871c842a140a9864a0f1475f40a78c32181c32040a5812e07d2050c4dd1969027e30e8e9081371014686408385a22b4a040cfa1046101fe7b5817708164084168835e80fb16c483640738baa3b8c039407b988e2c8413c8c3280e3182c65b856480df113c2e2860902d63b3c0248dd70a6214bc78180cd112a01b635584d880bf0e9c1d683a1120101763458f2d0f0633dc7884059857602d202bc01102f60604065838a80ab103410d405380a64334688405180a2015446f8155122101560a6815112bd01464a38903029e28ca026c6730d6e195a024cb910be221c2023c5e5045901162a485ce8087180c2e74041825e37ba01fcad5007e30bc13a8b1c807f0a0c13b8ae48077102c620403795b2309c60b827515f100c65ca8bf304ee2e8a012c2731865008e6238c2704ee305a010c5110b5e175200dc6191c063df200cc7670bfd005e2158762802b384c01b8562800300545df833717e200042418489093212845e68bdb1592005c65f857b1931005e19b8bf1002a2efc00084a1159212645ed8489179a005c2bd8b92802f005c5d98001090600545df833717e212645ed8489179a00ec2508ac900b612745f38cbf026e2e846c58b6919e21f143e78d7f01c9005e19b8bf1002a2efc00084a1159212645ed849d17ce120c0f88c7a800300545df833717e2005c564802517b600043c28ca71a1e015a000c337002a005c010802509b2134c5ed8bbf1592006c0008bf1215e2d4c0308023008a2e8434f801880470cdc00a8017004a2b240118bb3177e2fc46b28b7d003600045ed90af16a601fc84981d320122cc2011c3370042005400b802509a62f6c5df8ac9003600045f8802300de00c44278851194e1e2c79b8d0f193601f42708bf71662017408f4031866e00540118bbf00021ae45f84025802a2efc000833717e200945e68683193e0cdc5f88017159200545df8771003614dc0128bcd008e0004018807f038a1a0c01084d50cba1aa44268cf708e215a401f85cc80630cdc5f88025179a1a0c00a8bbf00021e32012c021066e2fc42598be7004a1de48094025804212cc5f38015177e005c564801b00020cdc5f880250fa21f5c653878b0ee21d3c2d68bb300de01fa012c02109662f9c19b8bf10002005c564874917fe00945a9813100c200c40208b3100da07140ec81cf03aa2ecc5be8b6900de0d546d7813f1742353c12d82e106d604440898cd7000e089c2c381811dfa1cba020c01715920cdc5f88e510106428c5d04031802a2efc00083370f1a2fc2012c02109662f9c19b8bf1000200545df801715921d245ff80250ee214dc3c680171592000419b8bf1002a2efc020880f16d236a472e8b31038a07640e78031176635445be402580020cdc5f88015193e2efa00fd0b50459006602184810b062df200bc001002a2efc19b8bf10cba01545fb903b17b6138c00b86a917123c5c427884d002600940138b31194e1f3c5b48b9302660b5422386c1053e38345ff8f3306a214e45be8bb317ce36b40f68e051741005e19b8bf10d0a1a0400b8ba0800300045fb8019003e2b2200cc019174209c419b8bf1153e0a141418bb300e22e4a00fc00117ee00645d0802104e20cdc5f88015177e016400f8b9305022ecc02484bb099a07c45e68bdb10722cc44898647101a2d4c67b82f51aba23bc0288b7c803f00040264019866e2fc413e827715920dec5c9400184e2008400a8bbf066e2fc432e8001174209f413b827b15922e4c5d98049005a02940f884bb099a20a45ff8bcd17b6) (ReplayFast.packedGroup 6 0x2fe45f786b50d0235f47f386da856f00ac0d78c2d056e3d042ea830505d50ade308862d107631e418282b6864717f44ac42f78bfa17e44ab42b981ea28420d7c1af0a2229da0d7c1af0a5a015c2dc80fb1bdd015e142805681bb117406e8502850b1c2c85d41af80563b2431085d31dea06ba07dc1a30c3a03ec69e405f8b02017a02bcef500ad08262c28d56836f3bd41e98047176906be395817f07a6011c0568b61176216c429e8922830340fc45d41418282060424490c083032f1c2508abe82832edc5de8497157903be1049016819f0dc4067801081b3184444c40cb882a0f8a015c02b11ad02b61e980471755019e07a8a1c80bf3db46a28dcc80af011c1e98ba880ab1aec05884de8057186c206802b0c163d4402a8f530b7231540b58d3b073e115410e80cb033a35247488d2508ea0d42023c181008d0156015860b00be0154065840d0c8a39fc7a8843900ae31dc102861b0a5a17d426f80ad0caa193415c8fe5065e1ca41fa842b022603642cb855d08ca11d42c6858b04de1d6c5d1806716aa2ff41718181036d03661e9862101b206045d585b703660ce206cc3290282175202fc40d0c3603bc015404780be1142015c02b18ee03647648305035e413416c8047050a18b4168c50f068d0a163088f40835f0364764830518ee413401580a9035e0c3c16c828512e2308c07a83bb137106be06c8ec9060a00ac16c83db0ffe31e415b8f4081b30d34015404790760bac63c82b6805700ac02380d9060a31dc16881ae85d72114404898908260c8c21b42d1a09a020c41d884518f2202415b8989082610dc1fc83a7132202a44cb42b7973e287a142c50f074e292a11bc83b18f22e7c4ce41b794120e8450241afa09a020c0a0c83b18f226745cf8a1081b3011c0158305028203620c0c05f05a105061cd8161035e050206ccc77209a186c31085690652020c41d8c7901b206047f2873d0dee1bc4000874717a506be213873d081a081454b8acf1c7e0adc0db81af002106060c08b9f11ca0eb44c9418191f20eb450440d997d22f742e984cb097e1334259848317e62f045658bcf0cba0a143418d4d08e1011e023802b18ee4134835808280cf33a41e98bb4808f011c395844b00ce31dc310832917ca0bac5ec4067808e112c3958bb1061e0f62023c02b18ee41340238083108a20241ed80a900cd020e2ea862b0a1e18444d140678c4231dc023832900ce020c3858ba88107310c1758c3e80cf188463b83291b3e186c1e7808301b2059c75b8c8f0002032c11b85e7033a16542c7806708ea14945bb8b9b06e61c1c16a8ab71381020e1e78c770652175441f877b060a367c0b4861b040a1cc46da87530d4606043ad8eb7191e08dc04185e7069e1c2c2df858103e23e441bd836d138d060619480d98c420bda023c04718ee0362023cc770652011c08dc61b08a5011e18783d717521c2c5da402b8236011c0c0802a85a30ef41d988fe83033b240a0c3bd07662412015cef50236011c76483d30056037e0c08d60805700ac06cc38120d900ae39c87351d9210b406f8f97060a050416882b71b9a072c2c2802b166d011e02380d902363b240b0c3bd074e2422023c04701b310b430d840d1fca1cf42128161036a209c1c140478236011c0c0811b060a011c2238ec9085a186c3ac8fbd01b10e062878a8081b31ce439a8731081a08141c08b2f18ba0ae47cc40479d9210b430d820501d6358467486df0e622cbc63b838101b202b402385f50af2310c18783d687030c3c1eb83850e3a361a0a0c3810281046e76484490c36046c02f845108a73f9437c8ce888a3241c1db8a2482371124225872b023603646ab411b9d921144182811b1f2e0ca42ea883f0ef61d4439881818df23db208dcec905a23734212818107a600ac59d8b5b02362bda228cce907a63122225cd2d145d11267648449073605ec225890707560c3c475444b875a0efc18789c088933b244868c7706520c142ea883f0f5610b430d8fbd081a355c0c38eab03b5111e21686c90d9e2cbc7b9843f8dda3db221ecb2f0dbe1af211fc8010bba20b411f43e78e16134a1cfc39f18a90d4620681691b3e0d421eec5e71c490f561e18e3e873f3a6469d438b8b5216c44434385848a3e8c7dd4383864a0e621c0c6d30d96195a1b8c37100210df62fc88d885270a4c03d4127824e17521bdc40d1dc23d721b6cc0b0a7e431462540d981960362040c429010104a62ea8ee302510b461688d4b06d90de677f8f3a86eb116c84543719a2636ca0d9c5110a1e29c20c0c1b3035a344c0c040d981b23bda0c0c1ad081a3bdc0c080cb043a0dbe2f480b486db32f40c0436987c628f21aec84506ab20241f1419d834e06721a8c21d046f032c11b434f834e163402d81f4869b16c42d4891a868f16a453f433d80b6411219dc50f122d0ce62928ba8866f18742148c7f045a06b47d043298a1e2982191c3f913210c062df8fd285ef2fa45ee82eb8b7e149216fc50f13450b7674b8db518b506760ce801085b7344c1fa42d98b5229aa16bc40d1d390b4e7b48f3c85a300340028180853724845e840a1876638547a740499f4e2e440248c090141098e2d489fe84871f741fc841305663d0c1ff423781b2004211ac235046e0a6a11fc72102a23aa20b0c207078608fc1928acf18a6098c12182b702c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2732204c2a121ba00ac4f84107820a187408381b6820b041447481b70c2204141508177081200ac1d485fb0c5a108e486884510120d7e47b83fb1fea2422171c3fb1905041608282e307b2143c03e899c85c70414204889a820b17ec30881050a1e18b441d8c790c22337c0db817714a1041620481b7054200ac2fd8177186e184445e84150209075e2118d0c820b22a417188bc82030404082801083a30ff40eb835f1e161eb40e88aae83af18c41fe835f03ae3c2a204c30b036d0f9672f8f0713cd0f660db82a18c360a821eac50d0a1e232a1d4c50f11090e160c588c086f30ea408a41b7836e2a021b4c50f11ad06de0db85fb070a0de420f861d06d10de648f89ab0b62073c1bc43698ed20da43b043a38ed22fa21c2c5b1123d0dee5e8870b17d10de65289087123d0dd634c8fb8804b00942c54373876e2bca1b7c5b10b5e16a44884369a0ba2fa20e4c1c91be50ca619488c4858b0ef4162401b885a006a1afc5fd1f1909763b4825c80bf160c02f4221879a088216bc3cf05ad0d462cc8b6680a71a2c029407f87e601fa04dc41d01350ba60158a8a85b710547e041b7950229a40db891f1356105430885fb0b6218ac6039087108a061c5288809084e1cf47af82da85c70fec11441b7836e2a02114c5b104510ade2fe83fd1da906de15b850f11ae0adc30e82e3028606dc77a804707a610b46ab8ff9035a2cfc59384e70e022eba171ca69123e25ac1718413143d0b8e1de8f57062a27f216dc36907aa278216ac809050d000e3d18002857318444cc42b784f629a2149c5b1077a420a143c413202906de0a181b684e73bdc116415787f621b20a1c61d02ae050c06880c702763bdc11541438c3a055c10a81431dee04ec1394215881605cc10a428188ae00f213dc07d123d09ce63f83f106de21f2015c313005509be20e8eec84d33ac416d425d8dbe10847b94259a0964342122c61b1fc9072e28889ce804b09bc2c6400f801e00246a581ca8047008c012827b0502303a03dc07b05262be413e8c2683832e340e0828104e630a20e0cc3d04ee3082012c025183d05960e08aab1576075c561411d8bf6246206ec0f511cd033e30887b9173d031620a8f29173d020e0418b54813b18740d18080805700ac53440838572266202dc61b1da5015e0b89024805700ac46b404b87763b52015c30500ae0314015804b0c121384296853706620b0430d870b15460de42fa84ed1782204c5ca82450df62cbc3ae404b8096015c310811309c214b429b83310582186c02d8aa317ba2d5408e8b3305aa35cc143405b8da2037404185b70b72016c2c285810e7a37ac18780cf014636d4034405b8c36059404e8cf500b63b620b2c61b08122a9416a830f0df23f943b283d707de0d842ab835e8107186c29680ef04b2038c067808302ca21c212cc759056d03be392837481c714b42c580651a91020e304852d019e367c0b280ef013a32cc2798aa48097182429682070c3a0c142fa84dd217d00ae182802b01c60dcc31080c50a9e044c02585970b6e16e40418525107621145a68c791012046c12c825d01ea31d4473425d84b20d441fe90ce809700ac071805705d2044c1b987350e721cf4751804b04b21c2c5aa830f0df609a45fe82e31745096612c8231128509664bf898312521044161404b97ba2d3454c830f17aa1d6c3ac826917ae2e6c35a868900960b8c36d88630fb2096412e83a317521c1c7178f9085d30ba438586fb0eb90ba601580e306e60ba45ee43738a1e268c118896285d300045e887070e8a2f4a071c30500ae00ac30e8def085a111c6a5901901c63fe47be8d131f7602c421e80de850f2f044098b94846f3c1404c8d988243177438f40c58242031411b4121860a08dc1fe8def1dea03b41aa8373086e111c2fe87ff1002201440387af105a1f6c3fd9061016e0c3c17485a90baa18ac28581210bba140c2228541143e29444f083a704aa0f943a0828685d31f8450e8a4f13ba09541f28fd705d10dce1aa83fd1f8a0dc63d78fd915010d56208841314190d464958b9f12810d3e287896285d716a44b342cb8b5e16a44af42b79e762cba02bc8d700ae29a20d7c7af107a1c7a02bc02b12d6015c062c2311355015e01581af00ae25ac51e82b70b6e0ecc17587b10f5e1fa440080db07c60f84062901d05964092062c50f018a292a175c50f0c6205248128a80856f0ecc15b87af10020f8c1f08feb15110ade81f8a8880af06bc015805712d60d3c15b82310766435c4738a2d132a104486f8d6910020bac4d142b784620adc4d3434f8462263a19cc5a91da90ade81f85a92179015e51e8237035e015c2df82b7018a0ecc528841121be35a44008a8105d71ebc15ed0e120490ade30e845315120af45284237805625aa0d7c8d7005606bc175834f005606bc15b83390c2214b44ac85fd0c5a08dc41e87af14260d445158ffd20fa38740a48a63121a18242dc85610606186c5af41778c3605da1a8c5af14bd0d3e19c81af13390ce60158339082a08c41a785d5108a0d544a4434f84620d1e2d7895c86730adc01581af12620cbc2ea883d108a1ebc40486311322053486f88e9145a265a197c5af133d0ade0d7802b056e0bae2888a59133e08c44ae42b78c4206bc160872b056e296c22585d517b2300411b85250dfe1bdc38284e117ea) (ReplayFast.packedGroup 6 0x38e2fc89ae81a7111452b40c98bf22a22058c325081605a475b814f08e9007621981fc8007007400140af831a16c410a40a78e161c1c0e0403b807628f204dc94d1dd2279a043c1d5032a3db2026cdef0c3e10b46b782fb08763db201dc03b055210b4805403b807602bc18a831d121a37bc07f8d570c3e10b4103804d016629a42028317010e0c941e0809b20360b9481a8375057e04c4167864d025a338465440879bde03fc216861f1ff2355c77d837f03123e6c80f404d863a05ec6608073085a187c7fc8d57035a03246f780ff014e05ec0a1804d0a3e037c39c87350b0a3c0c043850308be395c1f78ca908ee0d9202fc5f101610136304851f0c3e10b41038ab901c6137426d85b700be04ec004800501a605e422e82431baa1b34391804d165e1a3437186a082773bdc6e68deb027502be05782a8816318241278564815f1da430f8def085a3df40588d57040e02bc04d8f7907b22ae466084051f0a40640758d6108860f2c34a84b50b0a080c56986df050a35ec834836f15a20d0c0e58bd086872c6c44e432d8c122ae4296872508b63e4c1a18564855300ec5344203905237ba0edc5f91cfe29aa0ecc5111dc9043e61a818900721edc7c3403b807628f2081c45d08b6076201dc03b143d03461478d611eda1b8c376810f0e460cb201dc1db007603447db8cc112d60c542098103150204d667289fc8207355c6f780ff1b9e02340cc861f085a3fe40688ec9062a147c064831b0f6e35ec21e81030a062adc22e89df16b212b201dc203055200ec18a8def01fe187c2168ff90166238c09a8fb10c3e10b47fc8d571df63e6c6f7840b1cfe30441bf8fb28077080c01d896a8553050c4b54203840637f41fe85fd0826331c3078a8a8407037c39887390e6a01cc0bd8a511e06147c1fe85fd08260e9c83980b7021e247c6ab831b13aa061c1bc89dc82071464081813b01920aa20dac60f123905f60d58dea82f710b4212824502f61cf40da83830786209a043cdef1aae03fc0d68ef7010e35ec77c40e38c3e081c55c84dd09b614b40778b2f02fa038c5b181790405051e1fd900e81a3323c75b80d1018e051a21ec51f063640a20edca1f03b628f211bc5a11515083680c8d1683b7076c46b409f8a5a16e40d1809f046e34f20edc1db1d1e083421bc2e90c1e104c2d084a112d508362098ac1086e20043d789fd1dde25aa0edc4b109662a2c106891f0c1e076c2fc843c896701cc73f8d2f17d512c64b584b105d2183c1fe85fd0826168466344b187fa17f420984370f6a200440187af0f5641846ab818711ea01f42d883bd1f6912be6ff8cd31d6d12b65608c2d198d12ae1fd88f6894317f4801443d951239fc4b5437f840e0dfc21e83f48373081c21680eb1ac237bc0dc8d56851f1cec39b8f03021d09f664587f3208d03f630480fc83d702340f5828e821f140c670845b021d09de13b8ad7183a09f4606449f87d6379a141c009000a070a098c1311bdd06e617d81b884ef127c13b828315cd127e6188275163d045e5888b0f09262c12047c31b07a1001e0038116810f023c043801087df04fc685439387260e3a096c12d1bdd08ae0fb81f3012e17220a3cdcf0bce1794116822b07de040c09d871b028d11de18d83d688eb07cc04a903088e70cac0af882e84870324121433f812e17140fe41558e42055481f8ca1067d11c620882388487140c282845d09ba0042107c7af20f2083c2ec824288db1f04695446b83e616140fe4409840e37bc2168d6101d635bc20441158e660eac0c98ae30fe20452233c401200d1196042801088ab0c9473444538e662b8c2cd88311d3d0dd62138cdb1c7e0dd43b2443382ba05b400841598a52166c061400380060562139c76d16e22b1437d85850c85037606e88fa808b380c02242099c0e08247494217877610ca053c61d04e501163b380eb1ac210b410386170c0e029c31f85211f7a355c6f782170b0a0154022415788260e741908c8d02ad11465c68b13050631ba060c0c1017e02f446e40c190f6030443f4449837a3af21bcc3a520820de221ec43d057d085620c85d7210d04d66ab81351bde06ac59f82150275111e21387651ec20e62059c0b31501076e2d881da883310643998184888b27b47838952808f011c1e98b7287cb183c5e440b38bf602cc22385a30c1e076e315884510123d22059ca69088a047c0ed84450c3e1124223842d040e01cc059876905da0a8c37186df1ac20f94202824d05f60afc7bc8dcc8167076c2228449088e01cc22885a30c3e081c28786210ed20bb436f8d611ed20f9420283c101360c948088285057e31b405985490b990f962fd85a30a1e183c314883d0f5e0f92228c4450c3e0a8a057c61f085a02ba224c31314d1099e0c7873304cd11160ed844514d1111e0398a8a888b0c240398a8b0bf6168c287860f0c5220ec63c89ab1eca287a0edc1db14d110f617d843c83b70c7446b4163829205d40b181db030e02021f2c5fb07ca25aa21ed0271ed9102634a824c875322ac783888c84f7063c399857483a3168c43041c988362fb2039c073150106de1fe85fd0c2210540e8862b1daa07246034107882a0fec11c410591e6220c77288e080e701cc08383a900e606dc150827b121501ce039810706d101ce08281b721ba01f41508409118e02fc2d88073060e)) (q (ReplayFast.packedGroup 6 0x3f74389873f0d1a070204fc09f013a09047ee8bcb1985049608e804b1bde042c084843301da187c2148fd50b2e076c09d83650e260514043864f0e7e32a4370868d1f9e154c2e280eb159a3e84591870b039602dc1b68125113905166f781db023a187c2148fd50b7e16e439c85811a7e32a45668679050a049a09dcd7b061205140258def0216021c7098f8b0c42187c2148fd50b2e3f2c0d985c50e161c0428181af108a202409d81cb06da270c49990df138d06ce2e4828509a50516709804b0612047430f84291faa165c2df809d0e6a1ce42c082470dc2195c6fc86b101d61c2c3638127035e04ee0a2813a835f17540bec1b307aa23420a2caeb06da0eec194413b908a202441e87af1f9a034a093c1cb06da275a08ec61f16bd041e1ad834881ff049c59e889e81ab234c06a8242813b367c04e40899f9e373c00880891e0903be0b681f901262b841b240af9f9e16e407f809c812716fc04981f880e7143c1a78ee913ed014e1d488c28097012c1988305015d012e02580b3020e012c0598053023a01cc0da862b107a1ebc73f80ee820f168408340ef923223dc78388e280a7012c059805301de05144868107082a04ec491410780e62492077c0b311d1012e02581071bf605f40258597066202bc29680ef0dce186c14c87350e722cbc6fc86c682fb0d34025c17d0c22012c08381451cfe06bc315884510120cc405788f7121a238c2018415042e0c1c478418f8dce182430d82990e6a1ce478186e9165e1c9422d8caa82fb041c02988e88097041c0be818f066202bc02981b50c5620ec63c88e9028a243431781871dba03b420a884510120d7c183804b1b4a40bc7d88e6104c9012e0be8ac1009623c20c7c10702fa014c19880af054205dc4748611084618aa0bec5f91245041e2d8817d028a0cc4057818f077a074473f8da502922e14101810702ee0aa2101c611077a088c0c58b85082a08a41fd89eb02ee280a0e8c18f077a05f420a81b70c220cc40578ac11f523b5411c895102ee09220c7c17d028a0cc4057818f1cfe36947c081490c22421c315883b107a20fc418882d0f56291c535817714da06340e88c930e8632420c7c14502fa184419880af12b227c4774830b118d05f602989aa828b0cc418480ae820f18442fc8f811402041c52941058c1e0a72070c6092116423427f852f1e050346709855506c9030681e883c80ff12446324053866202bc7e5818f0c1e15a419880af00a602cc18583050e1601fc1018e7f01ce04140608b2a80ff0cec4424053866202bc029870b0e0e1be438086e90c3e01fc0be80d1180a2ab401a80330cfd01fe3108053066202bc184861f0e021be4383830706160c140c7856907ae01fc6f78d5702120bd477d8ff301c22e5c7d387750ba2072c1bd407f8852102c76f902100fe0c9c7d08081028a0bfa029c331015e063c2b482e10c4217344908def02160c24183870b0e0e0bd45ce821506d6021c5e2857100a508561eb8c25175605860b089c880f701ec70d8036840718842e6829a8397072c45041038a5a081c30490b309b6040a0edc2fd1fb63e220e0c26118f9063e0c78331219202ba0c7c331015e2a2c0398337031e165c07f834c831f0cc40578073066e18742148c7f021208b411780130012138417083310dce2d7c39c87350b0a16247818be117c62f14374818f0d0e2cbc36e845f048e21745dd8b8f194e3334723823b0906121c13880a2831f198c3328bbb19aa2e3a07fc52d206502be07f818f015d037606e8884835f17f447140af80ae02bc07f84210ed20c647f8803b0ad206f450f88e91212064c5c1825513c1069e7b1819318f220ec742907f0bae189420c4179880a09ba057c05701fe287c01d818f02f207242fe81a71cfe02bc4a841a7839217e40578a5282f305e40c7c3c1083a3fda0bcc569037a265c0c783ad16fe11045b940ff923e015c50f803b02f2104c0d38f4518f21ffc1438f5f13c203fc73f830f042903fe18780fe834f05e40d78e7f025a0f9442288091ebe069c1878976835f05e405980e307ca20f442287af1012069c63b89af200a24c20d3d04f02f326740e481db064504ee30785f90b3212ac66340ff88363d1463c883b0ffe07241a88f81050e280202bc057151503564498f07035e2362034cee71e0d015e034900d00ad01a609d8057063a015c01d8a1f00e600ac31084210ed2073c30d831905461d8408982dd04ba01a407f838b06fa035207fc0c9069a414206ac41b20a2301c1c2888a811b02342324069880a14b4304872508b603bc80e8cab0b0235ac051817900d23c6c196844280af2a2c09d8a69143e015c16a80d501fe27f40c1cce512d5035603980d51e8e17ec129807302d2367c0e081831d6e165c59f81a70405070646a85a903810b5602b8a80804b32b401242cf8b5216bc53941a7810a069c1cd81f281ab035417442538a1e094a02bc05715150aa62fc8a8e819f1444067421591ee06dc49f42038c22106c76a83fb13f9050e07a88d680af287c09d8a690286080c07f8195042a0aa402b82bf8b5e29da154c5a91511093e2d48a00848716a44584215958234c2101cdff0285070606481ada0a2235a0a1c0ff028639fc4b581b7123d06562fe896a828703241a686110c56211416a89fc827700ec4d5412d8bfa24c207fc31505d1) (q (ReplayFast.packedGroup 6 0x12c20d80a7064a0f1405480af046e3d2c603883d108a061c3d7880920de0a1c0a488c7080a0962057c2971ec902a62fe8569007e414445940a7883617f42b480a7046e301c0c988c0814f17f404fc5a120a102764d8897720fe0eec835409392a2069c4b740919406069c4f5408b8822265a03dc84510124052035c1fd03e6165c710400986160c1c0044063878a02c202dc5f9140100fe2d08262803b3ba449840138b5224f2004c0090026168402d4013803a29a2004c009003a0c244634009801239fc009801d061200fc308806a807f25e449682b91dd1002600e8009009600fc03d80890612291c4e683ab00c502260b4840b064a0f14818407b803a00fc308830900d7256477489f080b70a84545403f803a00240358013007e012c0b4899d1bfe11bc4d280b70a1e04a201fc01d002600fc54582a1133900fe00980e30c1e18ac41e87af135e24c47a7897c803b235c03d8e7f007e0074025807b02d2102c00485a11516367c02d85f70bf2413410e80cd0b5e022c53c405b8096367c3088415049e0fec6aa902d0ffe144463c822501da0b44817889514ed00fe00e807b1cfe004c7a0401d807e01ec0258fc900b634c41dd801c80f7235c01f802d846225aa004c04b00120f141e6839b002600b42cb807b02d2323c6ff8e7f03ea17dc0c38f41012202241948aec8123184416d83fb049d01ee0168597009600241e6839b007e184403d817103ea061c5348ac105b501ee01f802d009600241e6839b14d218442cb8ac11db60b6c40081870f5e07d40a4863105d500b6004802d1cfe01ea016c02d0096071404881710b722b0c0fa861b0dce063c5af8be301ce12d45968bc51c560dea048c03f009600241e6839b00c500b60258009079a0f141cd8013046e2a2c30789e1005a39fc0488093064618ac41d8c791ec6253a049c60f1582105416d82b703262542048c12d0c5621144048fcd12f23e7c44b40898b52290a03dc04b079a0e6c01f8063819229a402dc611158d00fe00989aa805b2a2c2d080c90c1e00b4315883b108a31e44048f631f9a291a016c0e30c5621144048fcd133900761fd89b4801300b4025801d03fa05b40ae81fb0856004c004805b033a1c1c10582bb020e210a004c1c300c62784004870700f500b6025801d03fa10ac1929001015210cc545820b0576041c42185a10e0e2fa2014cfc70d610076009804b003a078c0448029005a171401f902b0e0e379479e402d8096004c0448283007e1c1c70d8f3d17960d92014c0130856012c00e81e30112041480681870dce165c1928455012602442e2802d1d820504832862b107631e40148d37172e0e345af85eb0bca17bc2b2835905e5024631085c901222782049c6e720561c1c37e8ed305a617b414840919a6e2e5c709838d0ab20f9c67340898c3611ac5af403f93c2002669b8b9700c6070c13680091c4500b62a980d0805325d431789c6803b1b9c2cb8013009640340f9803f003a1c1c7668bb516fe2a2c4b8819314a10076025816902e240340098621003a172430d805b16be1c2c69c802906ae0d147098127172e2a4c179401d985a165c2df81050c5620f43d780290b7e05243738f9d1536384c325864f16be1d7c2f285ed0e1613fc00e80e7154a00b201fc04b02d205c4616814900260c9405490011a42041421982ef0c56082c0eb883d108a0fdc3d78809042225641ed8d310776249a016c0530c62224a014cd3713c100762df8d6709a5004e8648def061204740258013002a3ddc30f8429207201ac0768109086600740d1817b013a024c39c8091005200bc0168d9901f63fbc0778f23179632a43398fd11f9600fc053832907aa0b3c1dd8af0807f188429281cb13ae16bc07f401d80263ddc02581090866047400a861f085240e400e825f0122193c0448ca9053e0d9200eca8b00263ddc0258109086603b408e80150c3e10a481c806b003a193c0ed8e7106ca1c4c65486e11f9e03ac7d088950f6e0a14014802f1bb200fc0be80a6807f275c0e5859f01fd00767db804a802b079c6ab40138c3e10a4103804b013e0494009840b1d6e08647648169023a42146ab843b03fa193c0ea8f0f00660f3c654838d20b60d9c1268719050a01b455b8126802737bc025801d079e047404f8125085204240858d1d0866004c7e78fa1002a00fc057852d01ce0a0407d403f8c3e193c01e868d1bca332c146403d951606bc4f0401586a60052009cd7b003a0cc40258145013a0c2408e87350e7206cc616810b021210cc1e78d1d0736027c009847d007a2b44165905514b62154127403d839604ec14285af161d004e009811d0dce3f2c1cd82e11df2039c01e8459165e32a43598701050a278401f827715a219840da83290c460f6c40080d506e20d3a0dacb8d08a22cd4163823d0f8a216c36d86810d1230a20d9c429040e0d2c1a082471f1d05166bd8309023a012c04f801d03aa2a2c61683cf1a3a0e6c0a2828509ae06cc2cf8b0f15a2072a0d9c13b035f16845684145803a10a410382f115a504ee44e89c713662154499401d8096027c6f7810902160072092c32503420f148008dcd03fa0424219409f8c3e10a40258def1faa027c20582191d92321c25789e90239027e0258fb7013d034e0698961119e3f6453a409f823a187c214804b1faa37bc092809f210a) (ReplayFast.packedGroup 6 0x18840178285219500be2e28fd50a4a422200ac2ed002310b430f804d0112004479f811100233b2401e804d005e187c5af8def021602240848cb5002a000c008817c80671684039402f9d92187c5af8def021602240848cb5000600540198011805e042c0438109196a07f402a8ef109ae115c3578dcf002211cc1e840558e163f2a017cfb7210a193c0178d250ac500ce310804d007a149454580150b422f4200ac03d009a02246f78033041a3b5c044803d0b8a01340be804d007a02242e280330b722a2c00a8def00aa000c20780fe80ab165c2a7860f0c4e20f43d786210a4a187c1038d611eda1bc46a2805501a6338c1b64033811216e430f842d1faa37bc00a803d040e047408480a11dae182c6439085087600cc32784df0e2e1a3434e82b1159a2782050c003081e04746f7842d040e355c18682f107e900f601e8d570332187c2168ff90112081c05080a70a5e1da479c40a1807a355c0448609085a187c026820703c602843ce8fbd0bea151c29785451baa3ce437f8fd081430bb401ec089009a187c21680c3007a02846f740c39dae0a947de403d809a10b430f80890006030c01e850b0a22034453b844f00921b3406a82891a4a1a3407040d5887e3582068c5c514ed00f60888003081e10b430f804d0112034408e80f71b9a04240858cb501f619b43898d230cf642a41838049023e3cbc0fe8387007903460018a8b0c1e02242cb8def0212042c08e8cb50baa035441d40c3885a013404482070006103c077850b01be030c07e8dcd1a9640640838d27051d030e001808901de037c285840f0c1210b430f80c301ee3734084810b196a03ec69190a9089a0c0a061c0030112013406f8a8b0b2e37bc084810b196a355c30781a101a220dc40480c2823f3f4465940fd809a10b4103800301f903be077811181be000c207804d01ff03fc6ab4107a04e3ac456d40ff885a081c07ec30d1fc503be06f8003081e022421680ef01ee355a07dc6090ac2158c298845d010103de10381a1033e0c3432783f51a4a0aec65a82ad1b9d03be001804d1516037c833860f0112165c6f786270212042c41d8cb501ab20c46ab80d18e6218240c381a11b9e15d4327845d0a4e34942b240c3918a22e406d88be814f18242fa84dd01f9028605085b90a5a18740d1858d0c1203ec0308111089e145c7ca40a18b7214b430e81a30b1a10a467680fb00c2042405040498b8a0122050ccb510e1013618e80892192000c0a58d57009a10b4103840f07ea0c3406f409b800628fa044ca8901123edc764809b1516047c2cc860f0bf2000c5348b6506aa331a04dcd57030e3b24545811d0e623244419883f06a1022604d8089014e0282058c4130941029e7ad8a648113026c044800311b2029c4fd85fd10aa0ecc51d40a7813625b2050c09b01122a2c46c896d1402183c5a0409b813625ac05080af014d02864b580a1007602be81f87af107a16a406140a192d6026c04480af016240fc3d7883d0142093c061c121018502861fe80a0816317e4001817713ce1dfc2088a26815f0ff4057903f0f621ebc3f48801076610d41f08466815f000c45d409b800602bc0588a8b0c1e16641a8883d0f5e026a058c0b100763edc5458351107e1dec02b8950816302c4176895880af1c8402b40b1815e000c545860f0b320d4441e87af0162026e81f809a81632a2c1a8884510124124001894c815f022446d8351107a1ebc00181811125029e0018f5b145502260448a888133339453f4089a19200ec764896b207e1ebc41e83511515018e1d9833880af0e84823401d850641d465c80e88013007444d400380c6022404c8331001200ec001812d00ae287c83f884510120a1c035899c81330cc4004803b12fa000e198800900ae168400140899e8e012a001c04b00c63d1c0ca806300963d1c198800900ae183c3158845101220f43d78a1f0836301c0c88f0d01f203dc04480630a6e0264198804b038a24ec83b82110006084a04cc28714d10226198800900ae168402580631ce6065418e8009035a287a031c3310012015c30785690076287c03189ad01c618ac422880900d6413c4ce406ba01a012a031c3310012015c02580990b42022403583310012287c20d80a700ae183c025862b180e21140c98809015e018c523828713d502be49f828712b1022603583310012015c3078569143e02bc11b8088815f016c7c08e5506f902261988009143e015c035860f0c56414442288c710120a1c459406b863a0cc402580990012015c044806a81333f2461640898ad208da035c33100960f340048a1f0836029c02b85690c4241446038893030e064c0b4822100d6172404c8089117d02a61438f25028d029e198800900ae15a401d8a1f015e26b47a58845101225f4143899d0662002402b8569007602bc4d68f4b107a1ebc2fe897d20de0524053804b0c4210141e680a901620c9420e8363062e412c8298fb9072102c631083310096002402b8569014e00ec05789ad1e9620f43d785fd12fa41bc0a480a905061da418840af8662002402b85a113fa0cc40048a1f0836029c2fe80570ad2012c3108f4b180e20f442281870f5e20248378287029229a4054c3cd0455029e198800900ae183c2b4803b014e26b40548ee9113502a61988009007625f2053c5fd0662002402b8569143e)))) (q (q (ReplayFast.packedGroup 6 0xbe2d0802f11a500d602a8023080617f40018009002a004c0268e7300921b3401e8149006a057c0b785c50b422a2c296901d1a4a0c0478d861b014d00f62e28f7110e214bc39440238012004c739896a802b29dc02a8611002a076402688d6802b004c0048e7312c2013402a8013001239cc44983470a22175441d8c79173e0c244a240119a523c243f28d330a0d00260048a010012004c00185f9002201342d4872b002a1c8401e401580260c2400188a720a2287a008c05b0013004c008804d001201bc00a87690612044c0338b54802b002400889ae8013004c01f80090b7e16a41d14009802600445458009002a101c2cc85f913560d44828883b18f23d8c3b483091566283a00ac0130012013454580030022101c395889b1176341c00a806d118209c411983b507922e0460a4009809a000c009801100e62a2c30785991dd21cac2fc894d0012008c82883c90e42251418389350ed20ed46244073800622ec0578892807f17e40098011000601bc039872b0b5200fc8288309142900fe01f898c80e701bc00985f90b4e01cc0678309143d01ce001872b00de14442d38013002218844c887210ed231cc63885c90df63ae2037c04d0026000c3958d07007901b618c88a480d30a0c0f9404d863a004a01fcec7007b1da460040358c220304315402392de008c4b6402f8c2217ec0344023802a2542009c01314d1005639083a104f9004e00a8013005e184401185fb007a021c01a403d8046013200ac023002a27da01ac62d0a1e22ba009c02f0046005400989f9009a00f401a85fb082a1844127800316ca3e9201ec5fb00062d94308806d100e1fec316862b0a1a165c01f803d13e901b6065804c807b025c0b5833f03ea0e6c039402f80b6008e01e802f00460b8c46b4023805e00f42fd8023002600440018991113602fc28783b307b6200440387f90ff617543168f410bbe096c62a402f807a008c009800300aa01ec18d861107f601bc03685fb07f600bc544407b8bf601ec18d89be80f718441fd83bb1a620b6c2d4818700da28fa037c18703520b6c1d7839d138901b60b585b90a5a08646c081f703ea0fac063808503d500d60b585b918aa360401a80c7073e06740524023951600f402a85fb00450086307802080c7104c4c4405391a632c450d403d802a2a02011c3fb0b4234c2010c5a11f4900565348013002a014c0118055007a01bc010403d882a000c42288090079016e008897c804300844fa4053802a004402d805312f5016e0018845101225f420a803c80a7184438f89fa807b0f8c4f24015802601540118d55100e1fec01e816b00a60afc2d0801480a71754288806f14ed00f602a86111aaa201c3fd871f1511008e46b80131e9a00f40088c4107da30d40ad8ded01ae147c01180ed02023e044ce8a1308360b64786403d802631041f683f7186a056c6f680d71e9a0154308841500a6016c01e80ed1f560892029c4150c2231041f68c3502b637b406b851f004603b47bd8224807b008c2858cc8804736cc2328138802700440098023007a0ca415c89550bfa18b441e87af00a6306c0318e1d13dd00f601180110026000c01e89ab082a08c4036403d800600f4449896312920fe4641406d91a222bc6ee8f568047008c5344063800628aa011c01312d6015401180630462105430883b307c60adc40085af0b421ebc46782bd1515018e11880af11b1008e001802280ab00444d5402f882a18440314023846222ea00ad0251515004e534801306160054011802f026a287a017c9f70bfa0ff450d8d31082a1844100811900060a1c8638e770ffe20040508a3880470c2c0098963128a060c49d401586160044497801500222614672897a802b004c00889a28027004c001851f0616015420a802f012e113c2e2801500f63bc426c84d100da038403286ad0cda1ca438a852f10e2052401180930c623254048402f80aa25ac04482bf082a00ba044c003011216bc5184089943e184405840558a3e00440968055012e113c2e2801509b21abc04e4055802204b449781ff0066022402a832f0c5501562f08105145a0152044c8451012413c4c4407b812e113c2e280150ab21342039c18705b500be308802e80ab25ec4c281571329005604b8519038d004e0098a6b0b52004c5358013002a184417b862b107a1ebc0018959207e28aa00ac011000601544964013802a004c039804d015e2802039c013011202bc03d80b9082a026c04c80731431026e20a80d10dce026a068c39d01873d5c54140b989c201ec05783fd082a184410081190616288414387ff1002431c73b80a198f2083c11280b901f2054c41585af0a25026e52982450b422a3a044c013013616a403dc4150c221282009c07b082a184449e85f90112004c315408980060d7449b407b92da184438f807b010f10541ae407b8006252c308871f082a01ea039c3b31ead0056008801480ab262c057899a809b000c4f340158066005401ec011126100ce0018990805f0ecc15b4023884e0e6200ac0af134d004601e804d0112000c0088e731eb63edc6f78a8b0c1e005401d8cc120321da46b08f390c9e1c4c128802f00661da46ab802303c234d2011c7691af60c6401188a0805f01340088def002a40640018fb70ed235847ad80890c9e094479c87130c3e00ec545803d085a) (q (ReplayFast.packedGroup 6 0xfc0088a4907be3fa486c4071923e021c016876700e22852048c089119d022e04488cf010e29d40e98a1481130c54016808913ea3a9c4b08ead14ea3d5c1dd831b13ad0226043802d0826105450589810a461d9c77a8e870075021e701802c805f380c50a401b803600ba028c1491bc20142006c47b0016003429a407f80fe24e2040c0e700fe2cca038cce9007e2922037c209007501b62da8d9c80d701ac037806d00e22c1a03fc2c100fe223c05d895a80ff223c03ec0bd017e24fa039cc45187a139c59c407180de123c58c406f80d601b4251848d161101b625384a500fd01ae08b8b0f0952125462f40678bce3862031c06306da14fc57d405780ae2662031c36d00c6126c2428b0880c72bfc2488c4c80bf000c225405d8bd2372a02bca4114222724532811514cd014e325872680973b2c48f4049a0a634fa022cbdf0ade2f1a021c6170a3900fe1d2818b082a03d4095403d89ae134c2e087c28077185c32180430c8100d63b38ce88067181475040238c0e1b92001ca8b00062a3401182c10066103c3b381b88067008c51e896b0c2e148c7018ead055600ac1d98159018500062b685730001008e01183151405008e0018a8d004625ac291861705560564544402d800629f2012c9e30e4226fa00cc01f001e2a2c2de8018801f003c010ce03003d003e00f800f1d9628f200fc0031519003e007801b0006007c511401584ea005200fc01f001e006e6ab8def0032006c0f180ab0fa5007e007801f00060fe421783311f6e355c52a8a29030e1ccc40587ef100621b200fc00f00063edc6ab8def14de29540c3819f2156105c19083a10e660ddc54887eb10d6015a007ca1f001e235c1fc83b3135600462098f291ec9003e534800980063abc546400380120084001802d0042000c1828011143e0084007800318ee0084001804b006a10da007c0210006012c01a82e9143e004400f80250066003c84083a7132d00ce15a81a71495009600880210006012c01a82e90c1e287c20985a109420c9402e896b21020b5c1dd89e0803f0084025803511ad004650f802100060044025803505d2009400f402d860a00ea011c31513cd00860048a3c803f243401988c7013e2672007c2df113100260048023003e00b408780090046007c2d883b7004200b4035800f023a05dc3988a510642104406d87ff1002200c3f587e70ef60ddc3a881870e3a0b146e6810b02122a24296810300e1003e1fc800f143e2a240648413219e08fc114400f885a003c30d820500462ae426e807d11ae144453b90250b6e03940ba8196805b0084035802d001100c620a808a805b0fe44d5861108e2046c528402b882a018a010c009151600fc54480210012008c00f810f005604743988a8b0c3e01ac1db88d7005a32bc53b83db0b6207140118a8b0c1e187c310811d0e6200b431585d700ce1ffc40188310f561dec01881630ea2294438e87370e76017c7818fac805b183c2d880230c1a08140e28621107620fc41887ab0ef6058c3a8871d00be17d429385310aea061c07d80810ba2145c280402b804201ac004801f151600fc544861f07f20edc2d88023143e235c209803d219e0a4c2ec85db0ffe200428585110fc21fac53b826704f229444fe82b307fe0c7c015844701aa06ac0d880cd1f4d00ae398828f1b0e02dc19a80a8804301ac00480491515007e010830b001201ac00f8a8b00563bd44b585fd06aa2db2015c00900d626ac0db896a804300240e28011066216c400f8a8b0042355c77a80ad0b0a037a010c00900d601cc01689aa803f0114004c009123e0084216861f066200ac643801f01bd00ae0ca803500562a2c029806a804301ac01a802b15160c140104053876641ac83f402187660fe430780210bf601b40378f5300a64162037c5f914420df465880e280db17f4833812d018a2512010c3f9004200f420a898880d700445344033a0ae3e047a983228013002448f401186260c240358a3d0ed201ac01982cd063a01bc0088ce90842186c3b087311d721b5c0368087011201ee03d8a1e811300cc18e876900d60b34113408781b2226c0df88c080db222c47e88f700da23a2008c113080e2a2c48f8011143e2d5403dc0f513550046089889b116a063410085a30046072420d85d90bae0df47a281851166050c3dd8733076e35b41ff88c116ba0ccc1e3801116ad019e28585170eea1752019c06b063a1da4019806f12d63f2c01d80eb0dae01ec54582e919d200ec52888d713fa019c50f407b906a247a019c309063a01ec50f876902260c4c5aa803301ea22e203dc31d0ed2044c0378b5501ba01cc4d5861101ea3d544a1407381b23d54448406f8626002200fc207081a3fe40b3801f04d101b65cf80f5083611b2033c417064210040ff8eef01760acc3d687b30fea1f843ef85e30eaa1d5c69582e7059203b407880f304ae373411a8187027901761b48a8080b73bcc69f405583aa3582026c19b1bb501261d889aa808b20d44b5403f8c1e16ac2fc87211b62167201ec413004100d618a80088063169413d402f9d4e0112012c1c50095008e0e280b2802b122c02e401384e206ea004c9fd006a008c02a861100120e0477240098026002402a8023009a00d400a85c5000600bc545852d08421da415081cf0c3635c4012825d06321ab410d80311149) (ReplayFast.packedGroup 6 0x4600f8767123e000c18d80110002007c2e380150032006c03f808b1605006e586809b18a1006658b80a71771005e0368c61162a021c62c4015803e170c2e3803908c6398c09c800705f2005a008c01f0022181c2e385bd10e600540f784391d06127a00ac01f0b8e16f44398e830729004600f85c70b7a0054000c001010a079c1858011084e0e4a008c01f026604bc1f9832b011a02d42f48ea0801b0c6c001891f062a0034042801103ce07b418580948023021409b8133025e007c18a806700ba00440468433009900461e28325016a01641f883ed2062077c7fd400d923e000c00f804b0022007c291801f0c86006c1e281fb034a00fc0b681a919120c5400a8ef1001a11a2008c91f00060f14192801f00960c6c18a85c70b8616f436a8523061600940138019002211fc34d8028804f170c2e383c5064a009c34780298152014a013c3c5064a00a435883e92056078c1c74025862a21cc017801904d635dc0484015862a0052008c0610121002e0f1814f0fa5000e012891f0016007400f85bd0b86171c008831d14d20e6c18a8003158210541e7802708621ffc63c841500623d8c5428f57140500c64f58f571499009e4b7893512da254403884528023007c2de85c70b2e00441e7804500720c5401889b112ee25f44cb87330079004600f831d002229a2012c01f00160c74025808e803b3a4c00f401588f61dbc048400d8c9612046b3809080170c6c48f80550016007c749830b012e04cc00f8039063a0c540f685c30fa6003415380150006015a00ad02b06ca414c358400d803e04dc04b85c31a2a0214044839719fe01aa005c039123e007c02a80650b8e170c01283150a46005400c801d0c6a18dc43a847b0ede11e400581390ca619440748205001900962318a9500d1007600f8523062a374c23c89650e19005600f891f00ca171c02a8691123e0c2c73d8707062a00740f98063006e0c5400f891f003a07cc03187070dea01942e385c3052a1bf41858e7b0a46046400a802500920d843b1402580b600940364015971a009c037804f06620052037c6650cd6315a013cb8d20f6009c57e404f809e08ec3e287cd0f9e1e2c03c8ab515be2c144118aee802b1cac0128b87162a3184615801518b1007600f830b0a46015401c83151b2e04e4753801c80db01b4627808b160101b604d809c80cb015400f891f007207ec01f813f038601942918e8d00371c1c00d4055923e382400f404195ba006201ec071202a0eec61d403980de04c400f8d570082432418e83151d5a0c6c3b38ea71af6082406f8e930f6e1c3402a803d00321a5436f80391a8e01b42078365071207a2037c0410262007c30c810d00de0aac7648c871d5a35ec06f80a1003101be00f81310ece01ba01cc039031102a61f48cda811302a40448bbd00fe2f1a044c09901122eda04ac3c5064a07cc23a809507d20e4a054cbc3177202045e940a7810e318a052c521003d02863278460813b2c2c03f8b14812341d409c4009863a235c004807d9d5a007a004c00915020c4c18e876900fa40da007c607001e3a2c5454045863a29a2008c5bd0005000604e801f03ca07c40528dbb014e190c545851b0002185c05086031a2a00440228de50de643643274011815202440088bb681532f140408bba814f1d9c00f40a5813a007c0f281f10142179c1ee8d99216d028630b8ed0813f380c50f409d803e07c468f4045808a2dea008c49d002101de03b80108137126c008409989320042049c497002102462498010811712440084089891e0042043c48b00210206244801080ff12140084075894e0042038c6a70021000e217800280db10240dc406b8ece436a031c6711f3900060008b7880a301d4008403f83fa059448f403b9f7e1ef43d585a5077a0772017c69f0d260062016c161077e0eec1d589068037135c03580108033134c03180118032004452f4019805a00ec03880510036258401f8e5f0c0229d481f8a79076e05344d0802d005e106c00c8d6d14f500fe51b807f00a200fc00d8961122a29e4869806c80ff01fc0bc876b005901fe016876b1492268401f8e7d08922a2a028c02d0ed600b40288b710c2e180c37d864080a301fc03880510f621eac2108a3714f210140bc85ad088629241cd801b12c2268453c818b1edd01fe016803b98ce09cc5b8876b007e1bec01d405180a21ec43d5802d007e006c4b0891514f616941b98187031a319c4d04051805a1dac198807f007e006c0bf802d00a22daa03fce7d005901c6487803f807e01b618989f4807f00fc1848319063a00b43b4801b12c201c403f89d300da05647ac89d080ff00fc18e82c1005a1da400d896102aa020405d807f119a146c75d4081807e0ed41198769005a0c74038833106320b0400d8b8b07922b14756864f01ce092c592406d8036258444e89b712ea274c05d841b01ea184c0ac877d13a2142c75d403f86120c6418e802d0ed200fc038806d1d8a26ea038c2c1003618542de863b010101b60168ec50036258420188b7140e263451a80bb1eca106c15980f50f761efc3ee8799024500fe3b4841f1d8628da00dc01114b23abc01640198c2e01b2008c02d1d5a00b4044808b12c2004400d89a08023024401680890116258400c891f077a021c0388a8b0ece28547df87bf0fc600b430b841501ea))) (q (ReplayFast.packedGroup 4 0x2d1c05182af07a62d44011808102e60cf45a540058012001c5458613003e0294001851b0a1629a420a800512c6285c07a877d156202ec03b89f7061e2762002c009000629a450f850b0009001e0018009003e146c285803514d21054540800512860b0c506400581ea1e5c4b5400391ae000600f8ea5000601140028007001625a40228039000a001c185828b062a2b04000843110021ebc8028a86800b007c749801f0a46007c0198001000a0efc0064005803e00040e28005063a0c6c01a83d6800b007c2da85bb0002004414a8d150daa393c23184610cea398c002864b0cf2004c039801715de07340498014802f01d455384e715e9004e000831b061609ac00989db137a05443908b6e8023007c2dd801117522e9404c807f175a12f45d34011803e16ec55d8011175100562c18c388023026c5d2400d800e00040e2831d003e0c6c016800b006a272a005c3bd0001001e00f8ea70002011400583b9003e0c54003830b007200ac4be89311eae3ab44d2400b800e0c6c01c8976800f000402283bd1fc23efa001cea7003d000600f8767003e010c00e801f0a46007c48f85c30b8e0c6c00180390002002c2318e6302720c2c003400b923e000c18d800d0022007c2de800b034a00042e38041003e16f42e185c7063a016c66e805f002d) (q (ReplayFast.packedGroup 2 0x1a005c09f003d001e6c8801e800b181c00f40018042000446b8001003e1d9c002821f02263abc04180a5003e00043b38005001e247c0288007006a2a2c0c6803a800f001400f851b00021d9c007891f1d5e087c05283bd000e003c10f8e7f1cfa2a2c0de818d008d001e48f8051022609fc03d8aa91692) (ReplayFast.packedGroup 0 0x2403e8001000a25ac534800b1502074c0014001850a00044d54005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21245 : (runProg 6 (evenMask 217) (s21245,get4 s21245 0) p21245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h62 h64 h80 h88 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s21245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5492 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2338 45)⟩,⟨⟨Z166,Z4741,Z166,Z166⟩,⟨Z1004,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),Z1004,Z1004⟩,(R (R Z1817 u97 97) u103 103),(R u49 Z2576 49)⟩,⟨⟨Z329,Z4980,Z329,Z329⟩,⟨(R u88 Z1228 88),Z6845,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z1972,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z509,Z5225,Z509,Z509⟩,⟨Z1391,Z7323,Z1391,Z1391⟩,Z2223,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z745 u16 16),(R (R Z5570 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7580,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2435⟩,⟨⟨Z191,(R (R Z4791 u39 39) u103 103),Z191,Z191⟩,⟨(R u88 Z1028 88),(R (R Z6343 u16 16) u80 80),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1834,Z2626⟩,⟨⟨Z366,Z5036,Z366,Z366⟩,⟨(R u29 Z1255 29),(R Z6873 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u120 Z2073 120),(R u60 Z2962 60)⟩,⟨⟨Z544,(R (R Z5275 u62 62) u126 126),Z544,Z544⟩,⟨(R u60 Z1417 60),(R (R Z7421 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u60 Z2248 60),Z3413⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,(R (R Z5655 u39 39) u103 103),Z923,Z923⟩,⟨(R u88 Z1650 88),Z7712,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z2485 u80 80)⟩,⟨⟨Z267,(R (R Z4847 u62 62) u126 126),Z267,Z267⟩,⟨Z1095,(R (R Z6785 u16 16) u80 80),Z1095,Z1095⟩,Z1856,Z2753⟩,⟨⟨(R u65 Z440 65),Z5103,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z7010,Z1335,Z1335⟩,Z2157,(R u60 Z3054 60)⟩,⟨⟨Z563,Z5352,Z563,Z563⟩,⟨Z1440,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1440,Z1440⟩,Z2279,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,(R (R Z5717 u39 39) u103 103),Z969,Z969⟩,⟨(R Z1759 u97 97),Z7773,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2527 49)⟩,⟨⟨Z294,Z4912,Z294,Z294⟩,⟨Z1148,Z6811,Z1148,Z1148⟩,Z1924,(R u120 Z2817 120)⟩,⟨⟨Z491,(R (R Z5155 u62 62) u126 126),Z491,Z491⟩,⟨Z1355,(R (R Z7191 u16 16) u80 80),Z1355,Z1355⟩,Z2185,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z594,(R (R (R (R Z5395 u39 39) u62 62) u103 103) u126 126),Z594,Z594⟩,⟨(R u29 Z1473 29),(R (R Z7469 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2304 45),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5521,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z7495,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2360 109)⟩,⟨⟨Z175,Z4745,Z175,Z175⟩,⟨(R u88 Z1016 88),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1821,(R u49 Z2588 49)⟩,⟨⟨Z340,(R (R Z5000 u62 62) u126 126),Z340,Z340⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6850,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,Z1976,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z515,(R (R Z5233 u62 62) u126 126),Z515,Z515⟩,⟨Z1396,(R (R Z7398 u16 16) u80 80),Z1396,Z1396⟩,Z2235,Z3355⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z5593,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z7606,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2457 u16 16)⟩,⟨⟨(R u1 Z195 1),Z4801,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1032 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1838,(R Z2651 u56 56)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5059,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2084 45),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z548,(R (R Z5286 u39 39) u103 103),Z548,Z548⟩,⟨Z1421,(R (R Z7436 u16 16) u80 80),Z1421,Z1421⟩,(R u60 Z2254 60),Z3427⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z930 u81 81),(R (R Z5670 u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1735 u33 33),(R Z7731 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z277,Z4859,Z277,Z277⟩,⟨(R Z1116 u24 24),(R (R Z6791 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1860,(R u120 Z2764 120)⟩,⟨⟨Z459,(R (R Z5119 u39 39) u103 103),Z459,Z459⟩,⟨Z1343,(R (R Z7072 u16 16) u80 80),Z1343,Z1343⟩,Z2166,(R u60 Z3066 60)⟩,⟨⟨Z568,(R (R Z5365 u39 39) u103 103),Z568,Z568⟩,⟨Z1445,(R (R Z7457 u16 16) u80 80),Z1445,Z1445⟩,(R Z2289 u124 124),Z3491⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R Z984 u81 81),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1763 u97 97),Z7797,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2531 49)⟩,⟨⟨Z298,(R (R Z4935 u62 62) u126 126),Z298,Z298⟩,⟨(R Z1171 u24 24),(R Z6817 u64 64),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1943,(R u127 Z2828 127)⟩,⟨⟨Z497,(R (R Z5166 u39 39) u103 103),Z497,Z497⟩,⟨Z1359,(R (R Z7200 u16 16) u80 80),Z1359,Z1359⟩,Z2189,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z601,Z5443,Z601,Z601⟩,⟨(R u93 Z1484 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2315 109),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3635,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z694 u16 16),(R (R Z5534 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z7515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2386 45)⟩,⟨⟨Z181,(R (R Z4760 u39 39) u103 103),Z181,Z181⟩,⟨(R u88 Z1020 88),(R (R Z5845 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1825,(R u113 Z2604 113)⟩,⟨⟨(R Z349 u103 103),Z5014,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u88 Z1241 88),Z6857,(R u88 Z1241 88),(R u88 Z1241 88)⟩,Z2048,Z2916⟩,⟨⟨Z525,(R (R Z5245 u62 62) u126 126),Z525,Z525⟩,⟨Z1408,(R (R Z7405 u16 16) u80 80),Z1408,Z1408⟩,Z2239,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,(R (R Z5609 u39 39) u103 103),Z776,Z776⟩,⟨(R (R Z1627 u16 16) u24 24),Z7620,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2461 u16 16) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4806,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1039,Z6766,Z1039,Z1039⟩,Z1848,(R Z2678 u124 124)⟩,⟨⟨(R u88 Z389 88),(R (R Z5071 u62 62) u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1307,(R (R Z6944 u16 16) u80 80),Z1307,Z1307⟩,(R u109 Z2116 109),Z2999⟩,⟨⟨Z555,(R (R Z5301 u62 62) u126 126),Z555,Z555⟩,⟨Z1425,(R (R Z7441 u16 16) u80 80),Z1425,Z1425⟩,(R u60 Z2261 60),Z3454⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z934 u81 81),(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,(R Z7740 u64 64),Z1750,Z1750⟩,(R u113 Z2511 113)⟩,⟨⟨Z284,(R (R Z4868 u39 39) u103 103),Z284,Z284⟩,⟨Z1127,Z6799,Z1127,Z1127⟩,Z1866,(R u120 Z2776 120)⟩,⟨⟨Z475,(R (R Z5136 u62 62) u126 126),Z475,Z475⟩,⟨Z1347,(R (R Z7076 u16 16) u80 80),Z1347,Z1347⟩,Z2175,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z575,Z5375,Z575,Z575⟩,⟨(R Z1461 u124 124),(R (R Z7461 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R Z2293 u124 124),Z3500⟩⟩,⟨⟨⟨Z148,Z3864,Z148,Z148⟩,⟨Z989,(R (R Z5753 u39 39) u103 103),Z989,Z989⟩,⟨(R Z1789 u33 33),(R Z7816 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2552 113)⟩,⟨⟨Z303,(R (R Z4950 u62 62) u126 126),Z303,Z303⟩,⟨(R u88 Z1177 88),Z6832,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z1956,(R u120 Z2871 120)⟩,⟨⟨Z501,Z5196,Z501,Z501⟩,⟨Z1368,(R (R Z7294 u16 16) u80 80),Z1368,Z1368⟩,Z2199,Z3319⟩,⟨⟨Z611,(R (R Z5462 u62 62) u126 126),Z611,Z611⟩,⟨(R u93 Z1490 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2322 109),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),Z5552,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),Z7546,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2412 109)⟩,⟨⟨Z187,(R (R Z4776 u39 39) u103 103),Z187,Z187⟩,⟨Z1024,(R (R Z6318 u16 16) u80 80),Z1024,Z1024⟩,Z1830,(R u113 Z2614 113)⟩,⟨⟨Z353,(R (R Z5027 u62 62) u126 126),Z353,Z353⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6863,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,Z2069,(R u113 Z2934 113)⟩,⟨⟨Z539,(R (R Z5260 u39 39) u103 103),Z539,Z539⟩,⟨Z1412,(R (R Z7414 u16 16) u80 80),Z1412,Z1412⟩,Z2243,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u17 17),(R (R Z5617 u39 39) u103 103),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7697,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2478⟩,⟨⟨Z255,(R (R Z4830 u39 39) u103 103),Z255,Z255⟩,⟨(R u93 Z1077 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1852,(R u113 Z2714 113)⟩,⟨⟨(R Z401 u80 80),Z5092,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,Z6986,Z1322,Z1322⟩,Z2150,(R u127 Z3042 127)⟩,⟨⟨Z559,(R (R Z5332 u39 39) u103 103),Z559,Z559⟩,⟨Z1430,(R (R Z7445 u16 16) u80 80),Z1430,Z1430⟩,Z2272,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z959 u17 17),(R (R Z5709 u39 39) u103 103),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1754,Z7745,Z1754,Z1754⟩,(R u49 Z2523 49)⟩,⟨⟨Z290,(R (R Z4887 u62 62) u126 126),Z290,Z290⟩,⟨(R u88 Z1135 88),(R Z6805 u64 64),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1870,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z483,(R (R Z5146 u62 62) u126 126),Z483,Z483⟩,⟨Z1351,Z7121,Z1351,Z1351⟩,Z2180,(R u127 Z3242 127)⟩,⟨⟨Z585,(R (R Z5382 u39 39) u103 103),Z585,Z585⟩,⟨(R Z1465 u124 124),(R (R Z7465 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 Z2300 45),Z3506⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨Z997,(R (R Z5772 u62 62) u126 126),Z997,Z997⟩,(R (R Z1812 u97 97) u103 103),(R u113 Z2556 113)⟩,⟨⟨Z317,Z4968,Z317,Z317⟩,⟨(R u88 Z1184 88),(R Z6838 u64 64),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z1963,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨Z505,Z5211,Z505,Z505⟩,⟨Z1384,(R (R Z7300 u16 16) u80 80),Z1384,Z1384⟩,Z2218,Z3327⟩,⟨⟨Z615,(R (R Z5479 u62 62) u126 126),Z615,Z615⟩,⟨(R u29 Z1501 29),(R (R Z7483 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2330 45),Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3616,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z5497 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1508 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2356 109)⟩,⟨⟨Z167,Z4742,Z167,Z167⟩,⟨Z1005,(R (R Z5800 u62 62) u126 126),Z1005,Z1005⟩,Z1818,(R u49 Z2578 49)⟩,⟨⟨Z331,Z4981,Z331,Z331⟩,⟨(R u88 Z1230 88),(R Z6847 u64 64),(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z1973,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z510,Z5226,Z510,Z510⟩,⟨Z1392,(R Z7331 u64 64),Z1392,Z1392⟩,Z2224,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),(R (R Z5579 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z7581,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2440⟩,⟨⟨Z192,Z4793,Z192,Z192⟩,⟨Z1029,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1029,Z1029⟩,Z1835,Z2628⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5040 u62 62) u126 126),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u120 Z2076 120),Z2982⟩,⟨⟨Z545,(R (R Z5277 u39 39) u103 103),Z545,Z545⟩,⟨Z1418,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1418,Z1418⟩,Z2249,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,Z5656,Z926,Z926⟩,⟨(R Z1655 u80 80),(R Z7717 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2486 u80 80)⟩,⟨⟨Z269,Z4850,Z269,Z269⟩,⟨Z1102,(R (R Z6786 u16 16) u80 80),Z1102,Z1102⟩,Z1857,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u65 Z441 65),(R (R Z5107 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z7017,Z1336,Z1336⟩,Z2159,(R u60 Z3056 60)⟩,⟨⟨Z564,Z5353,Z564,Z564⟩,⟨Z1441,(R (R Z7453 u16 16) u80 80),Z1441,Z1441⟩,Z2281,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,(R (R Z5723 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1760 u97 97),(R Z7775 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2528 49)⟩,⟨⟨Z295,(R (R Z4919 u62 62) u126 126),Z295,Z295⟩,⟨Z1167,Z6812,Z1167,Z1167⟩,Z1936,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z492,(R (R Z5157 u39 39) u103 103),Z492,Z492⟩,⟨Z1356,(R (R Z7193 u16 16) u80 80),Z1356,Z1356⟩,Z2186,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z595,(R (R Z5401 u62 62) u126 126),Z595,Z595⟩,⟨(R u29 Z1474 29),(R (R Z7470 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2307 45),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5522,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z7496,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2362 109)⟩,⟨⟨Z176,(R (R Z4749 u62 62) u126 126),Z176,Z176⟩,⟨Z1017,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),Z1017,Z1017⟩,Z1822,(R u49 Z2591 49)⟩,⟨⟨Z343,(R (R Z5004 u39 39) u103 103),Z343,Z343⟩,⟨(R u120 (R u88 Z1237 88) 120),Z6853,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,Z2030,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨Z518,Z5236,Z518,Z518⟩,⟨Z1402,(R (R Z7400 u16 16) u80 80),Z1402,Z1402⟩,Z2236,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z5600 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7609,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1033 88),(R (R Z6749 u16 16) u80 80),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1845,(R u120 Z2660 120)⟩,⟨⟨Z380,Z5061,Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2089 45),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z550,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z550,Z550⟩,⟨(R u60 Z1422 60),(R (R Z7437 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2255,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z931 u81 81),(R (R Z5672 u39 39) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1736 u33 33),Z7733,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2506 113)⟩,⟨⟨Z281,(R (R Z4860 u39 39) u103 103),Z281,Z281⟩,⟨(R u88 Z1122 88),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1861,Z2770⟩,⟨⟨Z465,Z5120,Z465,Z465⟩,⟨Z1344,(R (R Z7073 u16 16) u80 80),Z1344,Z1344⟩,Z2171,(R u60 Z3067 60)⟩,⟨⟨Z569,Z5367,Z569,Z569⟩,⟨Z1450,(R (R Z7458 u16 16) u80 80),Z1450,Z1450⟩,Z2290,Z3493⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R Z985 u81 81),(R (R Z5736 u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1765,Z7798,Z1765,Z1765⟩,(R u49 Z2532 49)⟩,⟨⟨Z299,Z4941,Z299,Z299⟩,⟨(R Z1172 u24 24),Z6829,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1946,(R u120 Z2867 120)⟩,⟨⟨Z498,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z498,Z498⟩,⟨Z1360,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1360,Z1360⟩,Z2191,(R u127 Z3300 127)⟩,⟨⟨Z605,(R (R Z5452 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1485 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2318 109),Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R Z695 u16 16),(R (R Z5540 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z7516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2395 45)⟩,⟨⟨Z182,(R (R Z4766 u62 62) u126 126),Z182,Z182⟩,⟨(R u88 Z1021 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1826,(R u113 Z2605 113)⟩,⟨⟨(R Z350 u103 103),Z5015,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6859,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,(R (R Z2053 u39 39) u56 56),(R u113 Z2921 113)⟩,⟨⟨Z531,Z5247,Z531,Z531⟩,⟨Z1409,(R (R Z7409 u16 16) u80 80),Z1409,Z1409⟩,Z2240,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z5610,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7622 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2466⟩,⟨⟨(R u65 Z239 65),(R (R Z4811 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1044 29),Z6770,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1849,Z2681⟩,⟨⟨(R u88 Z391 88),Z5078,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1315,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1315,Z1315⟩,(R u109 Z2122 109),(R u60 Z3009 60)⟩,⟨⟨Z556,Z5317,Z556,Z556⟩,⟨(R u60 Z1426 60),(R (R Z7442 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u60 Z2262 60),Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R (R Z5691 u62 62) u126 126),Z936,Z936⟩,⟨Z1751,Z7741,Z1751,Z1751⟩,(R u113 Z2512 113)⟩,⟨⟨Z286,(R (R Z4874 u62 62) u126 126),Z286,Z286⟩,⟨(R u88 Z1132 88),Z6800,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z1867,Z2779⟩,⟨⟨Z476,Z5138,Z476,Z476⟩,⟨Z1348,(R (R Z7080 u16 16) u80 80),Z1348,Z1348⟩,Z2176,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z579,Z5376,Z579,Z579⟩,⟨(R Z1462 u124 124),(R (R Z7462 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R Z2294 u124 124),Z3501⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,⟨Z991,Z5754,Z991,Z991⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7831 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2553 113)⟩,⟨⟨Z306,Z4957,Z306,Z306⟩,⟨(R u88 Z1179 88),Z6833,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z1957,(R u120 Z2872 120)⟩,⟨⟨Z502,Z5197,Z502,Z502⟩,⟨Z1380,(R (R Z7296 u16 16) u80 80),Z1380,Z1380⟩,Z2209,Z3320⟩,⟨⟨(R Z612 u80 80),Z5464,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2326 109),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R (R Z5557 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z7552,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u127 (R u109 Z2420 109) 127)⟩,⟨⟨Z188,(R (R Z4782 u62 62) u126 126),Z188,Z188⟩,⟨Z1025,(R (R Z6326 u16 16) u80 80),Z1025,Z1025⟩,Z1831,(R u113 Z2615 113)⟩,⟨⟨Z354,(R (R Z5029 u39 39) u103 103),Z354,Z354⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z6868 u64 64),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,(R u120 Z2070 120),(R Z2942 u125 125)⟩,⟨⟨Z541,Z5261,Z541,Z541⟩,⟨Z1413,(R (R Z7415 u16 16) u80 80),Z1413,Z1413⟩,(R u60 Z2245 60),Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z907 u17 17),(R (R Z5625 u39 39) u103 103),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7699,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2482⟩,⟨⟨Z261,(R (R Z4836 u62 62) u126 126),Z261,Z261⟩,⟨(R u93 Z1082 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1853,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z5094 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z6989,Z1327,Z1327⟩,Z2151,(R u127 Z3043 127)⟩,⟨⟨Z560,Z5342,Z560,Z560⟩,⟨(R u60 Z1431 60),(R (R Z7446 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2273,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z960 u17 17),Z5710,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1755,Z7749,Z1755,Z1755⟩,(R u49 Z2524 49)⟩,⟨⟨Z291,(R (R Z4892 u62 62) u126 126),Z291,Z291⟩,⟨(R u88 Z1137 88),Z6807,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u109 Z1905 109),(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z486,Z5148,Z486,Z486⟩,⟨Z1352,Z7125,Z1352,Z1352⟩,Z2182,(R u127 Z3244 127)⟩,⟨⟨(R Z588 u16 16),Z5383,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z7466 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2301 45),Z3512⟩⟩,⟨⟨⟨Z163,Z4733,Z163,Z163⟩,⟨Z998,(R (R Z5777 u62 62) u126 126),Z998,Z998⟩,(R (R Z1813 u97 97) u103 103),(R u113 Z2557 113)⟩,⟨⟨(R Z322 u39 39),(R (R Z4971 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1190,Z6839,Z1190,Z1190⟩,Z1968,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z506,(R (R Z5214 u39 39) u103 103),Z506,Z506⟩,⟨Z1385,(R (R Z7301 u16 16) u80 80),Z1385,Z1385⟩,Z2219,Z3333⟩,⟨⟨(R Z616 u80 80),(R (R Z5481 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z7484 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2331 45),Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5510,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z7490,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2357 109)⟩,⟨⟨Z172,(R (R Z4743 u39 39) u103 103),Z172,Z172⟩,⟨Z1009,(R (R Z5805 u62 62) u126 126),Z1009,Z1009⟩,Z1819,(R u49 Z2579 49)⟩,⟨⟨Z332,(R (R Z4989 u62 62) u126 126),Z332,Z332⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6848,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z1974,(R u120 Z2883 120)⟩,⟨⟨Z511,(R (R Z5227 u39 39) u103 103),Z511,Z511⟩,⟨Z1394,Z7345,Z1394,Z1394⟩,Z2225,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),Z5587,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z7582,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2446⟩,⟨⟨Z193,(R (R Z4797 u62 62) u126 126),Z193,Z193⟩,⟨Z1030,(R (R Z6716 u16 16) u80 80),Z1030,Z1030⟩,Z1836,(R u60 Z2637 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5045 u62 62) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2078 u103 103),Z2992⟩,⟨⟨Z546,(R (R Z5283 u62 62) u126 126),Z546,Z546⟩,⟨Z1419,(R (R Z7434 u16 16) u80 80),Z1419,Z1419⟩,(R u60 Z2252 60),Z3422⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,Z5658,Z927,Z927⟩,⟨Z1712,Z7718,Z1712,Z1712⟩,(R Z2487 u80 80)⟩,⟨⟨Z270,(R (R Z4851 u39 39) u103 103),Z270,Z270⟩,⟨Z1113,(R (R Z6787 u16 16) u80 80),Z1113,Z1113⟩,Z1858,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z446 65),(R (R Z5113 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z7053 u16 16) u80 80),Z1341,Z1341⟩,Z2164,(R u60 Z3060 60)⟩,⟨⟨Z565,(R (R Z5361 u62 62) u126 126),Z565,Z565⟩,⟨Z1442,(R (R Z7454 u16 16) u80 80),Z1442,Z1442⟩,Z2283,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R (R Z5725 u39 39) u103 103),Z979,Z979⟩,⟨(R Z1761 u97 97),Z7776,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2529 49)⟩,⟨⟨Z296,Z4926,Z296,Z296⟩,⟨(R Z1169 u24 24),Z6813,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1937,(R u120 Z2820 120)⟩,⟨⟨Z495,(R (R Z5163 u62 62) u126 126),Z495,Z495⟩,⟨Z1357,(R (R Z7195 u16 16) u80 80),Z1357,Z1357⟩,Z2187,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z599,(R (R Z5435 u39 39) u103 103),Z599,Z599⟩,⟨(R u29 Z1477 29),(R (R Z7471 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2313 109),Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,(R (R Z5524 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1534 93),Z7498,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2364 109)⟩,⟨⟨Z178,Z4757,Z178,Z178⟩,⟨Z1018,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),Z1018,Z1018⟩,Z1823,(R u113 Z2602 113)⟩,⟨⟨Z347,(R (R Z5010 u62 62) u126 126),Z347,Z347⟩,⟨(R u88 Z1238 88),(R Z6855 u64 64),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2041,(R u120 Z2887 120)⟩,⟨⟨Z519,Z5237,Z519,Z519⟩,⟨Z1406,(R (R Z7403 u16 16) u80 80),Z1406,Z1406⟩,Z2237,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z5603,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7612,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨(R u65 Z227 65),Z4803,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1034 88),Z6756,(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1846,(R u120 Z2666 120)⟩,⟨⟨(R u88 Z382 88),Z5062,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1293 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2110 109),(R Z2996 u124 124)⟩,⟨⟨Z551,Z5292,Z551,Z551⟩,⟨(R u60 Z1423 60),(R (R Z7438 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u60 Z2258 60),Z3451⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z932 u81 81),(R (R Z5678 u62 62) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1737 u33 33),Z7735,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2507 113)⟩,⟨⟨Z282,Z4861,Z282,Z282⟩,⟨(R u88 Z1124 88),Z6793,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1862,(R u120 Z2772 120)⟩,⟨⟨Z471,(R (R Z5125 u62 62) u126 126),Z471,Z471⟩,⟨Z1345,(R (R Z7074 u16 16) u80 80),Z1345,Z1345⟩,Z2173,(R u60 Z3068 60)⟩,⟨⟨Z573,(R (R Z5371 u62 62) u126 126),Z573,Z573⟩,⟨Z1451,(R (R Z7459 u16 16) u80 80),Z1451,Z1451⟩,(R Z2291 u124 124),Z3495⟩⟩,⟨⟨⟨Z146,Z3860,Z146,Z146⟩,⟨(R Z986 u81 81),(R (R Z5741 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7802 u64 64),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2550 113)⟩,⟨⟨Z300,Z4942,Z300,Z300⟩,⟨(R Z1173 u24 24),Z6830,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1951,(R u120 Z2868 120)⟩,⟨⟨Z499,(R (R Z5176 u62 62) u126 126),Z499,Z499⟩,⟨Z1362,Z7240,Z1362,Z1362⟩,Z2197,(R u120 Z3310 120)⟩,⟨⟨Z606,Z5454,Z606,Z606⟩,⟨(R u93 Z1486 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2319 109),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),(R (R Z5549 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z7519,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2409 109)⟩,⟨⟨Z184,Z4768,Z184,Z184⟩,⟨(R u88 Z1022 88),(R (R Z6234 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1827,(R u113 Z2612 113)⟩,⟨⟨(R Z351 u103 103),(R (R Z5019 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6860,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,(R (R Z2055 u39 39) u56 56),(R u113 Z2928 113)⟩,⟨⟨Z533,(R (R Z5250 u39 39) u103 103),Z533,Z533⟩,⟨Z1410,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1410,Z1410⟩,Z2241,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z900,Z5611,Z900,Z900⟩,⟨(R (R Z1629 u16 16) u64 64),Z7688,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2467⟩,⟨⟨Z244,(R (R Z4824 u62 62) u126 126),Z244,Z244⟩,⟨(R u93 Z1070 93),Z6771,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1850,(R u49 Z2682 49)⟩,⟨⟨(R u88 Z395 88),(R (R Z5086 u62 62) u126 126),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1316,Z6963,Z1316,Z1316⟩,(R Z2133 u97 97),(R u127 Z3037 127)⟩,⟨⟨Z557,(R (R Z5325 u62 62) u126 126),Z557,Z557⟩,⟨(R u60 Z1428 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2269,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R (R Z5700 u62 62) u126 126),Z941,Z941⟩,⟨Z1752,Z7742,Z1752,Z1752⟩,(R u113 Z2515 113)⟩,⟨⟨Z287,(R (R Z4876 u39 39) u103 103),Z287,Z287⟩,⟨(R u88 Z1133 88),Z6801,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1868,(R Z2785 u126 126)⟩,⟨⟨Z478,(R (R Z5140 u39 39) u103 103),Z478,Z478⟩,⟨Z1349,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1349,Z1349⟩,Z2177,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z580,Z5377,Z580,Z580⟩,⟨(R Z1463 u124 124),(R (R Z7463 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 Z2297 45),Z3503⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,⟨Z992,(R (R Z5759 u62 62) u126 126),Z992,Z992⟩,Z1800,(R u113 Z2554 113)⟩,⟨⟨Z308,(R (R Z4958 u39 39) u103 103),Z308,Z308⟩,⟨(R u88 Z1180 88),Z6834,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z1961,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z503,Z5198,Z503,Z503⟩,⟨Z1382,(R (R Z7298 u16 16) u80 80),Z1382,Z1382⟩,Z2212,Z3323⟩,⟨⟨(R Z613 u80 80),(R (R Z5471 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7480 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R u109 Z2328 109) u125 125),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z722,(R (R Z5559 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1580 93),Z7554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2421 109)⟩,⟨⟨Z189,Z4789,Z189,Z189⟩,⟨(R u88 Z1026 88),(R (R Z6341 u16 16) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1832,(R u113 Z2616 113)⟩,⟨⟨Z357,(R (R Z5030 u39 39) u103 103),Z357,Z357⟩,⟨(R u120 (R u88 Z1247 88) 120),Z6869,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,Z2071,Z2946⟩,⟨⟨Z542,(R (R Z5266 u62 62) u126 126),Z542,Z542⟩,⟨Z1414,(R (R Z7416 u16 16) u80 80),Z1414,Z1414⟩,Z2246,Z3401⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨(R Z908 u17 17),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u88 Z1637 88),Z7706,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R Z2483 u80 80)⟩,⟨⟨Z262,Z4838,Z262,Z262⟩,⟨(R u93 Z1083 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1854,(R Z2731 u125 125)⟩,⟨⟨Z429,Z5095,Z429,Z429⟩,⟨Z1330,Z6994,Z1330,Z1330⟩,Z2152,(R u127 Z3044 127)⟩,⟨⟨Z561,Z5343,Z561,Z561⟩,⟨(R u60 Z1432 60),(R (R Z7447 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2275,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z962 u17 17),Z5711,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1756,Z7769,Z1756,Z1756⟩,(R u49 Z2525 49)⟩,⟨⟨Z292,Z4906,Z292,Z292⟩,⟨Z1140,Z6809,Z1140,Z1140⟩,(R u109 Z1906 109),(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z488,(R (R Z5149 u39 39) u103 103),Z488,Z488⟩,⟨Z1353,(R Z7127 u64 64),Z1353,Z1353⟩,Z2183,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z590 u16 16),(R (R Z5390 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1469 29),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2302 45),Z3528⟩⟩,⟨⟨⟨Z164,Z4735,Z164,Z164⟩,⟨Z999,(R (R Z5781 u62 62) u126 126),Z999,Z999⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2558 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z4977 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z6840,Z1193,Z1193⟩,Z1969,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z507,(R (R Z5220 u62 62) u126 126),Z507,Z507⟩,⟨Z1388,(R (R Z7305 u16 16) u80 80),Z1388,Z1388⟩,Z2220,Z3335⟩,⟨⟨(R Z617 u80 80),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2333 45),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5511,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z7494,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2359 109)⟩,⟨⟨Z174,Z4744,Z174,Z174⟩,⟨(R Z1014 u24 24),(R (R Z5817 u39 39) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1820,(R u49 Z2587 49)⟩,⟨⟨Z334,Z4991,Z334,Z334⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6849,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z1975,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨Z512,Z5229,Z512,Z512⟩,⟨Z1395,Z7374,Z1395,Z1395⟩,Z2230,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z768,(R (R Z5590 u39 39) u103 103),Z768,Z768⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7587 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R Z2456 u64 64)⟩,⟨⟨Z194,Z4800,Z194,Z194⟩,⟨Z1031,Z6720,Z1031,Z1031⟩,Z1837,(R u60 Z2648 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5057,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2083,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z547,(R (R Z5285 u39 39) u103 103),Z547,Z547⟩,⟨(R u60 Z1420 60),(R (R Z7435 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2253,Z3424⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,(R (R Z5661 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1733 u33 33),(R Z7722 u64 64),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2490 49)⟩,⟨⟨Z275,(R (R Z4857 u62 62) u126 126),Z275,Z275⟩,⟨Z1114,(R (R Z6790 u16 16) u80 80),Z1114,Z1114⟩,Z1859,(R u120 Z2763 120)⟩,⟨⟨Z455,Z5117,Z455,Z455⟩,⟨Z1342,(R (R Z7071 u16 16) u80 80),Z1342,Z1342⟩,Z2165,(R u60 Z3061 60)⟩,⟨⟨Z567,Z5363,Z567,Z567⟩,⟨Z1444,(R (R Z7455 u16 16) u80 80),Z1444,Z1444⟩,Z2286,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z983 u81 81),(R (R Z5726 u39 39) u103 103),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1762 u97 97),(R Z7781 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2530 49)⟩,⟨⟨Z297,(R (R Z4929 u39 39) u103 103),Z297,Z297⟩,⟨(R Z1170 u24 24),Z6815,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1940,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z496,(R (R Z5165 u39 39) u103 103),Z496,Z496⟩,⟨Z1358,(R (R Z7196 u16 16) u80 80),Z1358,Z1358⟩,Z2188,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z600,(R (R Z5441 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1483 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2314 109),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z692 u16 16),(R (R Z5530 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),(R Z7500 u64 64),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u45 Z2383 45)⟩,⟨⟨Z180,Z4758,Z180,Z180⟩,⟨Z1019,(R (R Z5841 u62 62) u126 126),Z1019,Z1019⟩,Z1824,(R u113 Z2603 113)⟩,⟨⟨(R Z348 u103 103),(R (R Z5013 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6856,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,Z2045,Z2893⟩,⟨⟨Z522,(R (R Z5239 u39 39) u103 103),Z522,Z522⟩,⟨Z1407,(R (R Z7404 u16 16) u80 80),Z1407,Z1407⟩,Z2238,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R (R Z5606 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z7618,Z1606,Z1606⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4805 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R (R Z6764 u16 16) u80 80),Z1035,Z1035⟩,Z1847,(R u120 Z2673 120)⟩,⟨⟨(R u88 Z385 88),(R (R Z5065 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1304 u81 81),(R (R Z6940 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2115 109),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z554,(R (R Z5296 u62 62) u126 126),Z554,Z554⟩,⟨Z1424,(R (R Z7439 u16 16) u80 80),Z1424,Z1424⟩,(R u60 Z2259 60),Z3452⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z933 u81 81),(R (R Z5680 u39 39) u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z7738,Z1749,Z1749⟩,(R u113 Z2508 113)⟩,⟨⟨Z283,(R (R Z4866 u62 62) u126 126),Z283,Z283⟩,⟨(R u88 Z1125 88),Z6795,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1865,(R u120 Z2773 120)⟩,⟨⟨Z472,Z5127,Z472,Z472⟩,⟨Z1346,(R (R Z7075 u16 16) u80 80),Z1346,Z1346⟩,Z2174,(R u60 Z3072 60)⟩,⟨⟨Z574,(R (R Z5374 u39 39) u103 103),Z574,Z574⟩,⟨Z1453,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1453,Z1453⟩,(R Z2292 u124 124),Z3498⟩⟩,⟨⟨⟨Z147,Z3861,Z147,Z147⟩,⟨(R Z988 u81 81),(R (R Z5745 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7804,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2551 113)⟩,⟨⟨Z302,Z4947,Z302,Z302⟩,⟨(R u88 Z1175 88),Z6831,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z1954,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z500,(R (R Z5181 u62 62) u126 126),Z500,Z500⟩,⟨Z1365,Z7245,Z1365,Z1365⟩,Z2198,Z3317⟩,⟨⟨Z607,Z5455,Z607,Z607⟩,⟨(R u93 Z1489 93),(R (R Z7476 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2321 109),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z719 u80 80),(R (R Z5551 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),(R Z7521 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨Z185,Z4773,Z185,Z185⟩,⟨Z1023,(R (R Z6306 u16 16) u80 80),Z1023,Z1023⟩,Z1828,(R u113 Z2613 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z5021 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1244 88),(R Z6862 u64 64),(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u120 Z2068 120),(R u113 Z2933 113)⟩,⟨⟨Z536,(R (R Z5256 u62 62) u126 126),Z536,Z536⟩,⟨Z1411,(R (R Z7412 u16 16) u80 80),Z1411,Z1411⟩,Z2242,Z3393⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,(R (R Z5615 u62 62) u126 126),Z901,Z901⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7691,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2473⟩,⟨⟨Z247,Z4828,Z247,Z247⟩,⟨(R u93 Z1076 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1851,(R u113 Z2713 113)⟩,⟨⟨(R u88 Z398 88),Z5089,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1321,Z6985,Z1321,Z1321⟩,Z2136,(R u127 Z3038 127)⟩,⟨⟨Z558,Z5330,Z558,Z558⟩,⟨(R u60 Z1429 60),(R (R Z7444 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2270,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z954,Z5708,Z954,Z954⟩,⟨Z1753,Z7743,Z1753,Z1753⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z288,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z288,Z288⟩,⟨(R u88 Z1134 88),Z6803,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z1869,Z2787⟩,⟨⟨Z480,Z5141,Z480,Z480⟩,⟨Z1350,(R Z7094 u64 64),Z1350,Z1350⟩,Z2178,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z581,(R (R Z5380 u62 62) u126 126),Z581,Z581⟩,⟨(R Z1464 u124 124),(R (R Z7464 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2298 45),Z3505⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨Z993,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z993,Z993⟩,Z1811,(R u113 Z2555 113)⟩,⟨⟨Z314,(R (R Z4964 u62 62) u126 126),Z314,Z314⟩,⟨(R u88 Z1181 88),Z6836,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z1962,(R u120 Z2874 120)⟩,⟨⟨Z504,(R (R Z5206 u62 62) u126 126),Z504,Z504⟩,⟨Z1383,(R (R Z7299 u16 16) u80 80),Z1383,Z1383⟩,Z2217,Z3325⟩,⟨⟨(R Z614 u80 80),(R (R Z5473 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,(R (R Z7481 u16 16) u80 80),Z1500,Z1500⟩,Z2329,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z724,(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),Z724,Z724⟩,⟨(R u93 Z1582 93),(R Z7556 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z190,Z4790,Z190,Z190⟩,⟨(R u88 Z1027 88),(R (R Z6342 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1833,(R u113 Z2617 113)⟩,⟨⟨Z360,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z360,Z360⟩,⟨Z1254,Z6871,Z1254,Z1254⟩,(R u120 Z2072 120),Z2956⟩,⟨⟨Z543,(R (R Z5269 u39 39) u103 103),Z543,Z543⟩,⟨Z1416,(R (R Z7417 u16 16) u80 80),Z1416,Z1416⟩,Z2247,Z3408⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z920,(R (R Z5636 u62 62) u126 126),Z920,Z920⟩,⟨Z1645,(R Z7711 u64 64),Z1645,Z1645⟩,(R Z2484 u80 80)⟩,⟨⟨Z263,(R (R Z4841 u39 39) u103 103),Z263,Z263⟩,⟨(R Z1091 u81 81),(R (R Z6784 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1855,Z2744⟩,⟨⟨(R u65 Z434 65),(R (R Z5100 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z7009,Z1333,Z1333⟩,Z2156,(R Z3049 u124 124)⟩,⟨⟨Z562,(R (R Z5350 u62 62) u126 126),Z562,Z562⟩,⟨(R u60 Z1433 60),(R (R Z7451 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2277,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,(R (R Z5715 u62 62) u126 126),Z967,Z967⟩,⟨Z1757,Z7770,Z1757,Z1757⟩,(R u49 Z2526 49)⟩,⟨⟨Z293,Z4911,Z293,Z293⟩,⟨Z1146,Z6810,Z1146,Z1146⟩,(R (R Z1920 u97 97) u103 103),(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z489,Z5150,Z489,Z489⟩,⟨Z1354,Z7180,Z1354,Z1354⟩,Z2184,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z593,(R (R Z5391 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1470 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2303 45),Z3531⟩⟩,⟨⟨⟨Z165,Z4736,Z165,Z165⟩,⟨Z1003,(R (R Z5789 u39 39) u103 103),Z1003,Z1003⟩,(R Z1815 u97 97),Z2574⟩,⟨⟨Z328,Z4979,Z328,Z328⟩,⟨Z1200,Z6842,Z1200,Z1200⟩,Z1971,(R u120 Z2880 120)⟩,⟨⟨Z508,Z5223,Z508,Z508⟩,⟨Z1389,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1389,Z1389⟩,Z2222,Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5488,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2336 45),Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21245 ok21245)
