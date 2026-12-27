import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35855 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408159) (lf 135253218738246) (lf 155655)) (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 738675560569667598) (lf 14832803997) (lf 14832803997))) (node (node (lf 92919001325703) (lf 3277145) (lf 8781623065464292442182) (lf 92919001325703)) (node (lf 101716168335497) (lf 783709906502271000) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 8855401020266358947884) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1062958374113345606) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 13087473688) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583686697) (lf 774704906270769180) (lf 7583686697) (lf 7583686697)) (node (lf 1071978770662473870) (lf 109963242962996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177957) (lf 82472767504396) (lf 16175177957) (lf 16175177957))) (node (node (lf 31337759301653) (lf 94568939765804) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 7895990176750040891422) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1008922871206674508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 7231952420594004721684) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 140753461313646) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 131952335110256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575993) (lf 8855401018067335692328) (lf 8657575993) (lf 8657575993)) (node (lf 70925010313305) (lf 738675561106538518) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 9597722763) (lf 3195235) (lf 9445831971600308535400) (lf 9597722763)) (node (lf 11745468587) (lf 7822320290746845429784) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 98967723868206) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 9445399573259522048008) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525703317) (lf 107212853313564) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 864791192469504054) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943791) (lf 7231871351402665394188) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 864790095440904244) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813337) (lf 864777994974527518) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565912) (lf 14228111444) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16376496348) (lf 129752439291926) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 8707836070477622345764) (lf 10000375941)) (node (lf 127005875314855) (lf 85772107743256) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 15973179502) (lf 843843) (lf 843843))) (node (node (lf 85771370446980) (lf 3244399) (lf 85771370446980) (lf 85771370446980)) (node (lf 95119232770189) (lf 123155503644696) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 109962840309806) (lf 15638012041) (lf 15638012041)) (node (lf 13282160193960349040712) (lf 140746616209416) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47830836387863) (lf 1080953531370700830) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 85770363306012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 131953610063926) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248952559) (lf 101164599672846) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269899) (lf 107215269232704) (lf 1269899) (lf 1269899)) (node (lf 106115288703129) (lf 954849990877544478) (lf 106115288703129) (lf 106115288703129)) (node (lf 977398781112287384) (lf 747682759421771784) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 7969876246530466807864) (lf 4765048839)) (node (lf 31338833174537) (lf 92369177608216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 7896071249239915102252) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 972868789379727398) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 3383707) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 711654511487467548) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 123156980039726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992018976014504) (lf 8707754990291166740488) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118207768879239) (lf 11275624488) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 8264898036627138740254) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 8855401031261475225664) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1675403390463279156) (lf 9445408587055846572052) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10551960982613777399822) (lf 13422362691) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 8264916056523206393896) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9396248588) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 129754720993336) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 130856380121176) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 14362894422) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 7822284270745919422504) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 972862741193359374) (lf 8523620447) (lf 8523620447))) (node (node (lf 110511187370117) (lf 3440987) (lf 9445777909713082318918) (lf 110511187370117)) (node (lf 128105521160357) (lf 8855247886883911794712) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 123156845821996) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 1062977065811017832) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 711654507528044572) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362444841) (lf 7895990175650529263644) (lf 4362444841) (lf 4362444841)) (node (lf 16107962568) (lf 8265096207105371308084) (lf 16107962568) (lf 16107962568)) (node (lf 1080994218402152620) (lf 107761535320076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48932092846103) (lf 878307492130979886) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968418967) (lf 783713205037154334) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 14362001484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 7969885233938512265236) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 6789149506826970382372) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1597566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922744) (lf 1008898683964227624) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585337444088922204) (lf 11007123492) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 963853888912982040) (lf 15772016811) (lf 15772016811)) (node (lf 13490512009) (lf 100067235512366) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 8707538817509052563464) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308953267) (lf 7896071240443822080028) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 900819989488533558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 7969876222341210996748) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007049) (lf 12080930868) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542185) (lf 105563719991326) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 1080981566769725526) (lf 119311441764553) (lf 119311441764553)) (node (lf 115457101795695841518534718) (lf 7305658333195195957270) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 9445777891021384646692) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 6641539518842936737816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412128261) (lf 7822230229749414133804) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 17180917883) (lf 1892581) (lf 1892581))) (node (node (lf 94568470126724) (lf 3482023) (lf 94568470126724) (lf 94568470126724)) (node (lf 95119165653132) (lf 10201579544) (lf 95119165653132) (lf 95119165653132)) (node (lf 7181279307) (lf 1008901980485681198) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960348811304) (lf 7305658325498614562824) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447049751) (lf 89620801896478) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 954848891365916700) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 109964048269376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837160) (lf 127552879132686) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478164998020038606868) (lf 1080971125838446656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992472) (lf 8855446048566051340318) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 972862740790706184) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 8781623057767711047736) (lf 13355786375)) (node (lf 2751766537) (lf 774702703892070424) (lf 2751766537) (lf 2751766537)) (node (lf 12027736542807803314182) (lf 864785694911365164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 882806692436803640) (lf 7315726437) (lf 7315726437))) (node (node (lf 122889) (lf 3539327) (lf 122889) (lf 122889)) (node (lf 855780147877691534) (lf 7822176177757792567324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663119) (lf 11677974574) (lf 1663119) (lf 1663119)) (node (lf 16040960235) (lf 8781623031379431981064) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 6420241643651337650206) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 123158187999296) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662517) (lf 108861583835156) (lf 16443662517) (lf 16443662517))) (node (node (lf 999886538786652302) (lf 116553870311491) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 7084333443002902364200) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 882790748511567884) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3326231) (lf 140749837434936) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 129757942218856) (lf 1204359)) (node (lf 99517413531813) (lf 15033720928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 105564391079976) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 10403086356) (lf 8523603999) (lf 8523603999))) (node (node (lf 900803497552822404) (lf 3375457) (lf 9445777919608686968920) (lf 900803497552822404)) (node (lf 1044936279962468516) (lf 7896026202248525037592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 11543756844) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 774708756574732316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 925741) (lf 7379508363183486566428) (lf 925741) (lf 925741)) (node (lf 14295916691) (lf 963869284760207412) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 129751768203276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092846089) (lf 107214061273134) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 98966650126366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 16107044940) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007731) (lf 9445777882225291624468) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 9445480653445977653284) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 6641530511643681980440) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1597507) (lf 6641611587432091074604) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 13154607172) (lf 17248821471) (lf 17248821471))) (node (node (lf 5167489029) (lf 3342697) (lf 5167489029) (lf 5167489029)) (node (lf 3020251173) (lf 83571340050456) (lf 3020251173) (lf 3020251173)) (node (lf 14564270277) (lf 7822284274044454305838) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 101164197019656) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 107212853723164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579221) (lf 864776898818342940) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 116560447045686) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194665) (lf 9445705820233207054348) (lf 7584194665) (lf 7584194665))) (node (node (lf 7969822186296669536392) (lf 954863182198366262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511025036863824265240) (lf 900806795349000222) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441666201) (lf 15033417824) (lf 119311441666201) (lf 119311441666201)) (node (lf 70927023611969) (lf 9445624760937472376854) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 8560262118987189125158) (lf 1543577607)) (node (lf 1384489) (lf 8264852997332330070040) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 7084369473998944649260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131))) (node (node (lf 2080497671) (lf 3277173) (lf 2080497671) (lf 2080497671)) (node (lf 129753983254668) (lf 6715326497336932417564) (lf 129753983254668) (lf 129753983254668)) (node (lf 1663115) (lf 8265096203806836424750) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 7969822176946659196936) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84023517546408279848181766) (lf 878296496611885096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 8855446047466539712540) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 1008911876090331200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 9076536752677232869390) (lf 16577896691) (lf 16577896691))) (node (node (lf 990878240020267148) (lf 13087801408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 1080950780444147742) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1098963530357309448) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 9445624786226239815748) (lf 11208417415)) (node (lf 57727112224777) (lf 774702707247513624) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 963864884029259820) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 972885282054144068) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 774708756306296856) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958111) (lf 100067638165556) (lf 1958111) (lf 1958111)) (node (lf 1941613) (lf 9445777875628221857800) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 94568939356204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 7379472335485979164702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 954873077803089992) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 130851816718356) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 622659) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 8264925063722461151272) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1062934733606715404) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 129755526299716) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 140753058660456) (lf 1335435)) (node (lf 125906229469349) (lf 123153758814275) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 1008898681950797864) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1044920335634071572) (lf 1827031) (lf 1827031))) (node (node (lf 900812294652502148) (lf 3490145) (lf 9445831962804215513176) (lf 900812294652502148)) (node (lf 1044936279962452104) (lf 7896071238244798824472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532535098123534344) (lf 7822230230848925761582) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626131) (lf 810733699330375708) (lf 99516339626131) (lf 99516339626131)) (node (lf 925761) (lf 7084369465202851627036) (lf 925761) (lf 925761)) (node (lf 1744981) (lf 12080627764) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 140746884644876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84122774184073) (lf 11677319203) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 8264961087021922041886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 963886876946251860) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753864851676) (lf 107762206408726) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 7969885242734605287460) (lf 9463472261)) (node (lf 100617059377319) (lf 702645109854011416) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 7822203208151649861676) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 14496235547) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (node (lf 119310502109321) (lf 105564793733166) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 86866519416862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 963856087936237596) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237781) (lf 963870384271835190) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363565) (lf 82472901722126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253979) (lf 13087719478) (lf 253979) (lf 253979)) (node (lf 106115288719529) (lf 10603823134) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622395033) (lf 698139315229851656) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248821441) (lf 101166076067876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 9445705834526858215462) (lf 2617368583)) (node (lf 57727112241189) (lf 756688305382555672) (lf 57727112241189) (lf 57727112241189)) (node (lf 954873085387358340) (lf 819749698637578284) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892515) (lf 1153011674963247140) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 7449468967) (lf 7822131141761518780444) (lf 7449468967) (lf 7449468967)) (node (lf 12249124504285601153092) (lf 8855401021365870575662) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080992019110461608) (lf 8707745983091911983112) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87421443301511) (lf 92369916100648) (lf 87421443301511) (lf 87421443301511)) (node (lf 1098979476296319140) (lf 10470015004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426915254295) (lf 8265096213702441074752) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 8781623034677966864398) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 7379472340983537303592) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 698139315498287116) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 107764488110136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751668233) (lf 3490135) (lf 8707908145663846449220) (lf 2751668233)) (node (lf 57728185999369) (lf 7895990173451506008088) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 7896161321232462676012) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 1107993270875504708) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 83567984533528) (lf 14161207443) (lf 14161207443)) (node (lf 385069) (lf 774704902915325980) (lf 385069) (lf 385069)) (node (lf 13624729743) (lf 8265006135112823734324) (lf 13624729743) (lf 13624729743)) (node (lf 110016382146554406048989228) (lf 9445831918823750402056) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551489900678) (lf 1080971124496269356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 774706005782396958) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 117661166649416) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 7231862348601457147924) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351843) (lf 963886874261880899) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 7379508369780556333096) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1153006726154289164) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 118760544075846) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 140750776959046) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 14228676692) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 100066832859176) (lf 8523358271) (lf 8523358271)) (node (lf 1810589) (lf 747682759824424974) (lf 1810589) (lf 1810589))) (node (node (lf 110511187370119) (lf 3342681) (lf 9076770970644182138950) (lf 110511187370119)) (node (lf 128105521160359) (lf 7084360455804573614104) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 117659287601196) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1071965573368102982) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801122323) (lf 83571339976728) (lf 46732801122323) (lf 46732801122323)) (node (lf 532527) (lf 7084333436405832597532) (lf 532527) (lf 532527)) (node (lf 1843401) (lf 1080962874132234292) (lf 1843401) (lf 1843401)) (node (lf 132507057823917) (lf 90169349013516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945346069) (lf 107213927465004) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 14227767372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 7305739396888977145876) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3195179) (lf 135256305746036) (lf 1089541)) (node (lf 8412526040113757855906) (lf 131954482593904) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 117659019165736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695256) (lf 747682760361295894) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11476770955) (lf 3309923) (lf 9445840978799563292776) (lf 11476770955)) (node (lf 11611234443) (lf 8855337958876459368472) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 7084369475098456277038) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 82472499068936) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 954848888547205148) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 819740902544556060) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 7305658327697637818380) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094446217) (lf 878307492533633076) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 7822284265248361283614) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691760790363645214744) (lf 8855446079352376918102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70927023792239) (lf 134150485868566) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 8781623046772594769956) (lf 11074117765)) (node (lf 100617059360903) (lf 702645113209454616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 783720901618548780) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 16510050422) (lf 876611) (lf 876611))) (node (node (lf 94567463469188) (lf 3285391) (lf 94567463469188) (lf 94567463469188)) (node (lf 130303739125925) (lf 1008889887871205400) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 900815591442022446) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040680) (lf 7969732104954111623176) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 47832447000599) (lf 10940039198) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 8265096193911231774748) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 1080963974583681078) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 107761669537806) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286173) (lf 954868679756505152) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 8855401012569777553438) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905540248) (lf 828747552714588168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 7969885253729721565240) (lf 9597689991)) (node (lf 57728185999399) (lf 756688308737998872) (lf 57728185999399) (lf 57728185999399)) (node (lf 47833655336967) (lf 8265006130714777223212) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 1044926383417786406) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 6346436651858344083484) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124504285601103884) (lf 1008901982499110958) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1925227) (lf 9445624753240890982408) (lf 1925227) (lf 1925227))) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 8855193846986918133790) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 117660629778496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 91269397528596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 8855211866882985787432) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715)) (node (lf 3211543) (lf 130854232637496) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 134154915053656) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 117660831432790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 7896071247040891846696) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261111941) (lf 3473755) (lf 9445840960107865620550) (lf 110512261111941)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1008900882987483180) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1153049058358591592) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509573) (lf 878288799225069596) (lf 46731190509573) (lf 46731190509573)) (node (lf 368681) (lf 8855220867485170778140) (lf 368681) (lf 368681)) (node (lf 5839167571) (lf 116560312827956) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 900815593925050414) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 7084360459103108497438) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 117656200593484) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 9445624759837960749076) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 1368103) (lf 5829873772398985314328) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 131952670539816) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585337444088922200) (lf 11141341222) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 1008889885857775640) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 819750798149206062) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 9445408580458776805384) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 10469531676) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308920467) (lf 8265006121918684200988) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1008906378532192310) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211053) (lf 9445615748240659480588) (lf 7584211053) (lf 7584211053))) (node (node (lf 828746454143238280) (lf 12080144436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 864777998329970718) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764505) (lf 14362329174) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105473) (lf 7969741119849947774998) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 7969822193439333613606) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 7084261376612771282968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505150469) (lf 8855247897879028072492) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925349) (lf 747687708499165220) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 129753983303844) (lf 6346391615862070296604) (lf 129753983303844) (lf 129753983303844)) (node (lf 5167996939) (lf 1080959575597350958) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960214593576) (lf 7969741112153366380552) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 84023517438318590189256710) (lf 86869874860062) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322573477) (lf 8855401011470265925660) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 900825487046672448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 130851414065166) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038606860) (lf 12885426211) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 833265998702641304) (lf 123155906297886) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761931) (lf 1044920334828765192) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 9076770962947600744504) (lf 10134610055)) (node (lf 7046766629) (lf 7895981166252251250712) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 8855337969871575646252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 891820483057057819) (lf 7852597349) (lf 7852597349))) (node (node (lf 106505) (lf 1597475) (lf 106505) (lf 106505)) (node (lf 1071961176664260774) (lf 8264898035527627112476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827015) (lf 7084369478396991160372) (lf 1827015) (lf 1827015)) (node (lf 15906726091) (lf 9076770936559321677832) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 810742495423397932) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258007) (lf 6641602572536254922782) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1008911878103760960) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547861) (lf 118757188632596) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459926) (lf 116561319460940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 7379481348182792060968) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 891797947766325260) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 108864805060676) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 130857453863016) (lf 1335431)) (node (lf 95119098552453) (lf 15033172035) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 864783495888109608) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 747682760227078164) (lf 15101321431) (lf 15101321431))) (node (node (lf 900812293645844612) (lf 3408225) (lf 8781713147352444665944) (lf 900812293645844612)) (node (lf 1044928033423917192) (lf 8264961083723387158552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 7084360467899201519662) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 7969624018563054534664) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657363) (lf 878296495806578716) (lf 86321931657363) (lf 86321931657363)) (node (lf 532521) (lf 8264952078723155656732) (lf 532521) (lf 532521)) (node (lf 16309215443) (lf 8855446060660679245876) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567834670) (lf 130851279847436) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10330573028832560988180) (lf 1008901984982138926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 810734802801426462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 131949851967564) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985325) (lf 90170020102166) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 7969822192339821985828) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 6715317487938654404632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 7084333445201925619756) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 13154345028) (lf 15101305049) (lf 15101305049))) (node (node (lf 3020136461) (lf 3178861) (lf 3020136461) (lf 3020136461)) (node (lf 7315234859) (lf 7896161310237346398232) (lf 7315234859) (lf 7315234859)) (node (lf 15638012101) (lf 7896071250339426730030) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 810737553727979550) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 8265105215404137693238) (lf 134704470319301) (lf 134704470319301)) (node (lf 8657969261) (lf 8707908114877520871436) (lf 8657969261) (lf 8657969261))) (node (node (lf 972878684850667656) (lf 12214255651) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719541) (lf 954849988058906654) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 16107159664) (lf 123709622493385) (lf 123709622493385)) (node (lf 70926084087873) (lf 9076770944255903072278) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 8707836071577133973542) (lf 2617319431)) (node (lf 2751782949) (lf 8855148807692109463576) (lf 2751782949) (lf 2751782949)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351))) (node (node (lf 3154370575) (lf 3252619) (lf 3154370575) (lf 3154370575)) (node (lf 1433647) (lf 7084261378811794538524) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 8855392014166615818286) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 7305793433487435923464) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87421443301523) (lf 783718705078321192) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 123155772080156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1080969471202000960) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 7969741115451901263886) (lf 16443662547) (lf 16443662547))) (node (node (lf 120956816408724) (lf 105564056043584) (lf 120956816408724) (lf 120956816408724)) (node (lf 499763) (lf 10604232734) (lf 499763) (lf 499763)) (node (lf 104576584825608356753915930) (lf 1107970729612066824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8560262135479863541828) (lf 13355901063)) (node (lf 3825541129) (lf 6641611576436974796824) (lf 3825541129) (lf 3825541129)) (node (lf 127008023060679) (lf 1008900880974053420) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1044942876092203076) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 878300893584719896) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 6641602571436743295004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826959) (lf 819754096684089396) (lf 1826959) (lf 1826959)) (node (lf 62129722466349) (lf 8781713103371979554824) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7895918115861830975622) (lf 107213927055404) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 774706002426953758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 13422395464) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 1597516) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 8855220874082240544808) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1071941932861472780) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 134153572876356) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597579) (lf 3227943) (lf 135255768875116) (lf 1597579)) (node (lf 99517413499013) (lf 16107462768) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 11274911784) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1071941933398343700) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3514795) (lf 9445840970003470270552) (lf 1138699)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 7896017207143898185774) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986864231) (lf 8707502788712033533960) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525670547) (lf 819740898585133084) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161132335144) (lf 819740899189112860) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 46734814781461) (lf 7896071254737473241142) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 7305649320498383061004) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462613) (lf 11678277678) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 123159530176596) (lf 53332287332377) (lf 53332287332377)) (node (lf 17181868268) (lf 108861718052886) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 96218610196615) (lf 7895909108658213191704) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 7895990184446622285868) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 14496784472) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3342701) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315234829) (lf 8855401009271242670104) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 864786794422992942) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309060) (lf 107212987531294) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 1008892084881031196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 8855446061760190873654) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194349) (lf 9076473702282449567758) (lf 16175194349) (lf 16175194349))) (node (node (lf 1286299) (lf 100064014393398) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 86869874933790) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638600) (lf 698140414741495816) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141303419248833) (lf 107763145932836) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 3825541159) (lf 7822176175558769311768) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 7379562415175108132908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 828753601303609382) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468943) (lf 7895918118056491204636) (lf 7449468943) (lf 7449468943)) (node (lf 12249052438445024641036) (lf 117659421818926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8855486620552901755048) (lf 9445615746041636225032) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 100615985504407) (lf 107213658619944) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296319124) (lf 6346436652957855711262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426781003799) (lf 116561118134336) (lf 65426781003799) (lf 65426781003799)) (node (lf 16309182643) (lf 9445705821332718682126) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551816850382935736334) (lf 963880284506996808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007679) (lf 774711499985092648) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 698140415009931276) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 108863999754296) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151881) (lf 3539287) (lf 9445777908613570691140) (lf 4899151881)) (node (lf 101716168335525) (lf 8264925054926368129048) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503777927) (lf 8855392013067104190508) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 1153029267149291588) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161436819) (lf 954846689523949592) (lf 14161436819) (lf 14161436819)) (node (lf 7583686701) (lf 7895981168451274506268) (lf 7583686701) (lf 7583686701)) (node (lf 16040681615) (lf 105565196386356) (lf 16040681615) (lf 16040681615)) (node (lf 16175177963) (lf 9445840926023005159432) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 6641611579735509680158) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 123158724870216) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 7305649324896429572116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 698139315632504846) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1106053) (lf 3473695) (lf 127557845188696) (lf 1106053)) (node (lf 55528894275589) (lf 116561319805012) (lf 55528894275589) (lf 55528894275589)) (node (lf 4228309039) (lf 819747499614322728) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 882790748645785614) (lf 1826911) (lf 1826911))) (node (node (lf 110512261111943) (lf 3359067) (lf 9445705852119044259910) (lf 110512261111943)) (node (lf 128104447402121) (lf 7379508360984463310872) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 963864886713696300) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1044953871208480856) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 107212585287704) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583834159) (lf 783712102170083356) (lf 7583834159) (lf 7583834159)) (node (lf 1974473) (lf 12080218164) (lf 1974473) (lf 1974473)) (node (lf 16175177901) (lf 91268860657676) (lf 16175177901) (lf 16175177901))) (node (node (lf 31337759301641) (lf 810743601377476654) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 8855220868584682405918) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 116556688949324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 7969822183543728963604) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 140753863966836) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 1335422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744825) (lf 8855446054063609479208) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 882790749182656534) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 7896026214343152943150) (lf 14564270279) (lf 14564270279)) (node (lf 6912794663) (lf 6124994647185017716744) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 954870333855924252) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 864776895462899740) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 8855337975369133785142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796782) (lf 7969741114352389636108) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 119307280490633) (lf 98961147322420) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 7896071241543333707806) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 123159664394326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 115457138711704186634616894) (lf 135249997512726) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 9445705833427346587684) (lf 13221601413)) (node (lf 127005875364007) (lf 6346391613663047041048) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 17180917787) (lf 942147) (lf 942147))) (node (node (lf 94568470126730) (lf 3309935) (lf 94568470126730) (lf 94568470126730)) (node (lf 130303739125901) (lf 131951596797976) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 954858784151928878) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 8707601867903835865096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 47830836371475) (lf 10603749406) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740181) (lf 8855392004271011168284) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 12214845494) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248952557) (lf 108861181181966) (lf 17248952557) (lf 17248952557))) (node (node (lf 10478020865789331144716) (lf 1008911880586788928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288604825) (lf 117658348077086) (lf 106115288604825) (lf 106115288604825)) (node (lf 1008925627771322520) (lf 882790748243132424) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3219847) (lf 135250937036836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 8560181064089500958776) (lf 10134560903)) (node (lf 57727112241161) (lf 6420241640352802766872) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504451858498) (lf 8855301941074556616748) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 1062940781927301158) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739465) (lf 3441023) (lf 1006739465) (lf 1006739465)) (node (lf 131404458746023) (lf 6641584557038233780252) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663175) (lf 131953073193006) (lf 1663175) (lf 1663175)) (node (lf 7449976939) (lf 8560262102494514708488) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 92369580261406) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 963875881829974080) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724904574675183108148) (lf 101165002326036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 105014031999119) (lf 109959619084355) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 94569274638376) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 134152767569976) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 135254426697816) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1080987066810892384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341871) (lf 8265006128515753967656) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1062934733740933134) (lf 8523604055) (lf 8523604055))) (node (node (lf 110512261243017) (lf 3539291) (lf 8707908156658962727000) (lf 110512261243017)) (node (lf 128105521160329) (lf 810731504266543128) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 131952938975276) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1071986464089030764) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 756694358065217564) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583670313) (lf 95667980976156) (lf 7583670313) (lf 7583670313)) (node (lf 14430150867) (lf 8855401024664405458996) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574827) (lf 118756651761676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48929945329673) (lf 900827139535339566) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 7379508364282998194206) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1080987063388209228) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805122822326) (lf 9445705824631253565460) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8560036937906308562980) (lf 2483134469)) (node (lf 30239724216359) (lf 6198808653873847435288) (lf 30239724216359) (lf 30239724216359)) (node (lf 17181450430) (lf 1080956278002286632) (lf 17181450430) (lf 17181450430)) (node (lf 1585337444088905816) (lf 12349300792) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1080947480969445400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 7379562416274619760686) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 13087506460) (lf 117110136348821) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 8855301932278463594524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530437) (lf 12214435894) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211049) (lf 8707754992490189996044) (lf 7584211049) (lf 7584211049))) (node (node (lf 972861642219094152) (lf 13087703092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 900806791993557022) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509769) (lf 131956428636256) (lf 123709622509769) (lf 123709622509769)) (node (lf 70927023743073) (lf 9445480645749396258838) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 8560118003799113007142) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 711652309108768792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 98967589650476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885))) (node (node (lf 2080497675) (lf 3195253) (lf 2080497675) (lf 2080497675)) (node (lf 129753983303820) (lf 6420178592157042720796) (lf 129753983303820) (lf 129753983303820)) (node (lf 12175328511995280900106) (lf 11677564974) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789404841) (lf 8707610875103090622472) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84023517546408279848181778) (lf 107212987940894) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702322573461) (lf 117658213859356) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 954868679756578880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 12886237248) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495894168) (lf 1008893186406088734) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778323) (lf 1062934733338279944) (lf 778323) (lf 778323)) (node (lf 3391749) (lf 108862791794726) (lf 3391749) (lf 3391749)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 7969885260326791331908) (lf 11208351879)) (node (lf 31338833158153) (lf 8855211858086892765208) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 109962706092076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 891820488761327684) (lf 7047258181) (lf 7047258181))) (node (node (lf 149534520999944) (lf 702645109250031640) (lf 149534520999944) (lf 149534520999944)) (node (lf 1071952929991475342) (lf 92369446043676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1958087) (lf 8264961099116549947444) (lf 1958087) (lf 1958087)) (node (lf 15906726059) (lf 9445705818034183798792) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 6715389548831227346974) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 131954281152576) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 127553281785876) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459918) (lf 123151745384515) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 104465551409306) (lf 7822203205952626606120) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321749) (lf 972862741059141644) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 118760409858116) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 134155988795496) (lf 1597575)) (node (lf 125905692598437) (lf 15033983072) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 7896107275837910876200) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 828747553519894548) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 9445795934007196483672) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 100065759117336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12101532535098123534404) (lf 7379508373079091216430) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7986815079) (lf 8707493781512778776584) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190675) (lf 783715955829489692) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583834153) (lf 98966515908636) (lf 7583834153) (lf 7583834153)) (node (lf 14430134419) (lf 123157382692916) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 134149814779916) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573028832560988168) (lf 1080959579020197934) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 819741998700740638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 1032268) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985309) (lf 91269531746326) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 7084252369413516525592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 7379481350381815316524) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 13288128539) (lf 17248821469) (lf 17248821469))) (node (node (lf 5167620109) (lf 3195245) (lf 5167620109) (lf 5167620109)) (node (lf 4094009381) (lf 8265096191712208519192) (lf 4094009381) (lf 4094009381)) (node (lf 13490495625) (lf 8265006131814288850990) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 108860778528776) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 864780749256523806) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 8855401025763917086774) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969257) (lf 9445777877827245113356) (lf 8657969257) (lf 8657969257))) (node (node (lf 972878684850651272) (lf 12215148598) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974313) (lf 963857187447865374) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622493337) (lf 698134917183275016) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248952545) (lf 9445705825730765193238) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 8781623047872106397734) (lf 4764803079)) (node (lf 31338833174565) (lf 86871619387416) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 8264961094718503436332) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154468903) (lf 7379409283991684235292) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 116559910174766) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 7969876220142187741192) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100615582834835) (lf 878307491728326696) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 131951865233436) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 12885524544) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 7969822180245194080270) (lf 16443662515) (lf 16443662515))) (node (node (lf 120956816408716) (lf 107215269642304) (lf 120956816408716) (lf 120956816408716)) (node (lf 499739) (lf 6420241649148895789096) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1153006725885853704) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 8781623064364780814404) (lf 13356032135)) (node (lf 7046897705) (lf 783709903146827800) (lf 7046897705) (lf 7046897705)) (node (lf 118210990497927) (lf 11543347244) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 864780748853870616) (lf 14161191059) (lf 14161191059)) (node (lf 3154485289) (lf 6715389547731715719196) (lf 3154485289) (lf 3154485289)) (node (lf 1958031) (lf 864790089602433076) (lf 1958031) (lf 1958031)) (node (lf 13429734148749317144652) (lf 9003074032256896827400) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7896026205551489900690) (lf 1008900885470511148) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 8855211861385427648542) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 7896161336625625464904) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 135249863294996) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 352291) (lf 8456339523) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 95668786282536) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1098963530625744908) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 135253084520516) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 140753327095916) (lf 1335443)) (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144030826654) (lf 92367433072680) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 1107970730417373204) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3539297) (lf 8781713156148537688168) (lf 1006739467)) (node (lf 3154485291) (lf 105563317338136) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 8264952088618760306734) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657349) (lf 864780749122306076) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 7896026204447548293148) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 8265006136212335362102) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 7969732107153134878732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280507029) (lf 13087653934) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558581) (lf 819742002056183838) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 1008922873220038740) (lf 48933972287513) (lf 48933972287513)) (node (lf 17181868252) (lf 118757322850326) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 9445624768634053771300) (lf 11074084997)) (node (lf 127005338443943) (lf 8264843990133075312664) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 15570526312) (lf 827459) (lf 827459))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 117657945423896) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638143177) (lf 900815588086579246) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 954849988058832926) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1080949679992700956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 123157516910646) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 90169483231246) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 101717107875993) (lf 8855392005370522796062) (lf 101717107875993) (lf 101717107875993)) (node (lf 8265118743802991411352) (lf 10402988040) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141303352131776) (lf 108862657576996) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 9445777892120896274470) (lf 2617434119)) (node (lf 2751782921) (lf 8264898033328603856920) (lf 2751782921) (lf 2751782921)) (node (lf 8412670170696942895236) (lf 864785691555921964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 882796796832153638) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 8855148809891132719132) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 963865986225324078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1049465172316979368) (lf 7969885227341442498568) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118208171548823) (lf 1008913530189774888) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098977826827436180) (lf 6420223629252828135454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 954868682575216704) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019665060905138) (lf 8707908115977032499214) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 7822194198753371848744) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 9395462156) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 118759604551736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899282953) (lf 3178841) (lf 8560262136579375169606) (lf 4899282953)) (node (lf 92919941079177) (lf 8855220865286147522584) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 116559775957036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 972886381565771846) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362461225) (lf 8855211860285916020764) (lf 4362461225) (lf 4362461225)) (node (lf 14966907023) (lf 864790092957876276) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873069) (lf 78074720927756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253401) (lf 11543273516) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 7084333437505344225310) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 131954818023496) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390070) (lf 7969732111551181389844) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1400995) (lf 1008922871206674499) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 98967321215016) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 698140415144149006) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 129755660517446) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 1138821) (lf 3490079) (lf 129756868477016) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 14362001475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 7379562412976084877352) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325701) (lf 3391835) (lf 8707908146763358076998) (lf 92919001325701)) (node (lf 101716168319113) (lf 8264952076524132401176) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 8855446056262632734764) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1153040262265569368) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190542357) (lf 734173611149213724) (lf 46731190542357) (lf 46731190542357)) (node (lf 925743) (lf 7822203199355556839452) (lf 925743) (lf 925743)) (node (lf 1974497) (lf 98964502839348) (lf 1974497) (lf 1974497)) (node (lf 15906676909) (lf 101164465455116) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346057) (lf 864786796906020910) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968418983) (lf 95668115193886) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1080981565829988428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 8560117993903508357140) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 140753998184566) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1032259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953567416) (lf 123156577386536) (lf 12953567416) (lf 12953567416)) (node (lf 12987084341976450695256) (lf 1044920335768289302) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 954846689524023320) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 8264961095818015064110) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 7305586267904576503816) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 1008892084880957468) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 109963377180726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007061) (lf 954862082686738484) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 8265006123018195828766) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709622509781) (lf 131955757547606) (lf 123709622509781) (lf 123709622509781)) (node (lf 115457138711704186097745982) (lf 140747555733526) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8707908128071660404772) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 6420178589958019465240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55531042086981) (lf 810742496027377708) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 17181139072) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 774704907278172292) (lf 3342703) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739076749) (lf 1080947481909264408) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 963865983540887598) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 9445471630853560107016) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836371463) (lf 13087522846) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025331) (lf 116558702215196) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 8265042170506912530496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248952553) (lf 118756785979406) (lf 17248952553) (lf 17248952553))) (node (node (lf 10478164980977407000588) (lf 1080969474624847936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495992488) (lf 963857190132301854) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 891797947497889800) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 140748495257636) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 8707836081472738623544) (lf 11208302727)) (node (lf 3825541157) (lf 6715389545532692463640) (lf 3825541157) (lf 3825541157)) (node (lf 12027664485213765386246) (lf 105564659515436) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 122893) (lf 3506559) (lf 122893) (lf 122893)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 1080959576537169966) (lf 1958091) (lf 1958091)) (node (lf 7449960523) (lf 8707836055084459556872) (lf 7449960523) (lf 7449960523))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 756691607272882206) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 8855446067257749012544) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662549) (lf 107762072190996) (lf 16443662549) (lf 16443662549))) (node (node (lf 855771350710796430) (lf 109964250038344) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 6715398561528040243240) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 828747552983023628) (lf 1663131) (lf 1663131)) (node (lf 3293463) (lf 135252279214136) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 140751984918616) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1080987068958376032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 8855301938875533361192) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815))) (node (node (lf 756688309476966532) (lf 3318163) (lf 9076843038133824847960) (lf 756688309476966532)) (node (lf 828755251310133384) (lf 819738700165857304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 1080958477025542188) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845))) (node (node (lf 83417800140907063963435012) (lf 878294296783290396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532525) (lf 783712105525526556) (lf 532525) (lf 532525)) (node (lf 16309199059) (lf 117659824472116) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 127552744914956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48932092846101) (lf 95668450983982) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 810734799445983262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 15033172044) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040507) (lf 8707908119275567382548) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 8707610890496253411364) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 6420169582758764707864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17181450424) (lf 11275321384) (lf 17181450424) (lf 17181450424)) (node (lf 15101321433) (lf 13153894427) (lf 15101321433) (lf 15101321433))) (node (node (lf 42333143932939) (lf 3309929) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 10201169944) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 864786791067549742) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 91268592222216) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 85770363232284) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 105563585773596) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 100064014467126) (lf 134704738771155) (lf 134704738771155)) (node (lf 8657969263) (lf 8707836057283482812428) (lf 8657969263) (lf 8657969263))) (node (node (lf 972878684850667668) (lf 864791194952532022) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 109961766567966) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509721) (lf 1080987064327864416) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023743041) (lf 7969822184643240591382) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 7969885243834116915238) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 7895918115857467949080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 810742499382820908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163))) (node (node (lf 3154239499) (lf 3228021) (lf 3154239499) (lf 3154239499)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925323) (lf 7896161322331974303790) (lf 1925323) (lf 1925323)) (node (lf 128108608430249) (lf 9445480638052814864392) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84023517546404981246148614) (lf 774711505823563816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 963856090620674076) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 963875879145537600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 140747018862606) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86321998758028) (lf 12885450816) (lf 86321998758028) (lf 86321998758028)) (node (lf 864792845361676440) (lf 131951999451166) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778315) (lf 1071941932593037320) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 118758396592166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 8560181070686570725444) (lf 13355835527)) (node (lf 57728185999397) (lf 94568200896536) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 954857684640301100) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 972885277557686299) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 878288798956634136) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664260750) (lf 756690507761254428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1630351) (lf 8855256909476329340980) (lf 1630351) (lf 1630351)) (node (lf 1071986469458493610) (lf 8707908112678497615880) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118209782145159) (lf 878307491996762156) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 7084324430306089467934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 12885934144) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443416757) (lf 129752305074196) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140077751713934) (lf 131952334995532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 7895990182247599030312) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1044920335097200652) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 135255500439656) (lf 1204363)) (node (lf 99517145063557) (lf 123156242088032) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 109962437656616) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 882790749048438804) (lf 15101321375) (lf 15101321375))) (node (node (lf 900812294652502150) (lf 3473761) (lf 9445804941206451241048) (lf 900812294652502150)) (node (lf 1044936279962468488) (lf 864774696439644184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101460469257547055112) (lf 810743595539005486) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274567) (lf 9445363544462503018504) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108257235091) (lf 878297595318222876) (lf 117108257235091) (lf 117108257235091)) (node (lf 925737) (lf 810733703289798684) (lf 925737) (lf 925737)) (node (lf 8929188018558074372242) (lf 131953475846196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 135249326424076) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573028832560971784) (lf 1080971124630487086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 7822239229252087496734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 117661971955796) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248919773) (lf 101165136543766) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 78582687194285503361908741) (lf 3359035) (lf 7969876235535350530084) (lf 78582687194285503361908741)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 783720898263105580) (lf 614467) (lf 614467)) (node (lf 17248821465) (lf 13288824902) (lf 17248821465) (lf 17248821465))) (node (node (lf 5167751181) (lf 3244397) (lf 5167751181) (lf 5167751181)) (node (lf 3020201997) (lf 8855392002071987912728) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906181) (lf 8855301942174068244526) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 118756383326216) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 878307491057238046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 954848888547278876) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007239381) (lf 117659958689846) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107241) (lf 81373390077966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 12214362166) (lf 237595) (lf 237595)) (node (lf 101717107974297) (lf 1080950779504328734) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 698136016694919176) (lf 119311307448473) (lf 119311307448473)) (node (lf 17248952513) (lf 91270471270436) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 9076770953051996094502) (lf 1543626759)) (node (lf 22542605918217) (lf 6420223625954293252120) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404162) (lf 100067101294636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892547) (lf 1071946881670430756) (lf 1892547) (lf 1892547))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 3154436111) (lf 711654508132024348) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 954858786970566702) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 8560172030501967134728) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118207768879251) (lf 900827139132686376) (lf 118207768879251) (lf 118207768879251)) (node (lf 828761849185206420) (lf 1080949680932519964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106488855) (lf 105561572606016) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 8707836058382994440206) (lf 16577880275) (lf 16577880275))) (node (node (lf 990878240020267148) (lf 109956263641155) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1007677) (lf 7084324435803647606824) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 698136016963354636) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 140748629475366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3424599) (lf 9445705851019532632132) (lf 1122313)) (node (lf 7046766601) (lf 7822203197156533583896) (lf 7046766601) (lf 7046766601)) (node (lf 15503909063) (lf 94566456328236) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 1071964473856475204) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 878307490654584856) (lf 12013723795) (lf 12013723795)) (node (lf 4362461229) (lf 7084324429206577840156) (lf 4362461229) (lf 4362461229)) (node (lf 16040681671) (lf 7896071253637961613364) (lf 16040681671) (lf 16040681671)) (node (lf 13429734148749317144620) (lf 9445795890026731372552) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7896026202252887867526) (lf 1080958479508570156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 94568603549726) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 116561655005256) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260727) (lf 140747421515796) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 417827) (lf 13087260748) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 783718702595293224) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1107970729880502284) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 140750642741316) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 135255903092846) (lf 1597587)) (node (lf 125905692565637) (lf 16107724912) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 116559507521576) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 10403102742) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3162467) (lf 9003074085033454960744) (lf 5033287691)) (node (lf 90068884478223274941366282) (lf 864774699795087384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 8855247898978539700270) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927719) (lf 8707529810309797806088) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 864776894858919964) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 8264961085922410414108) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 105565330604086) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 9445471633052583362572) (lf 16175194287) (lf 16175194287))) (node (node (lf 101715094462601) (lf 95668451393582) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 7379562407478526738462) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287234073) (lf 131955623329876) (lf 53332287234073) (lf 53332287234073)) (node (lf 17181802716) (lf 127553416003606) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 8560262117887677497380) (lf 13221568645)) (node (lf 100616656707719) (lf 8855139800492854706200) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 8855220876281263800364) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 15838961772) (lf 942183) (lf 942183))) (node (node (lf 774704907278172292) (lf 3211631) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238057828838834188) (lf 963853891597418520) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270217) (lf 8265042160611307880494) (lf 14564270217) (lf 14564270217)) (node (lf 62129453998121) (lf 135249057988616) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 30238650343447) (lf 1008895937332641822) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 10469605404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 1008906380545622070) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 91268994875406) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 105564055633984) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 116558836432926) (lf 106115288703145) (lf 106115288703145)) (node (lf 1008925627905638552) (lf 738675560167014408) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162371) (lf 118758262374436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 7305793459875714990136) (lf 4764917767)) (node (lf 7046766631) (lf 8855193843688383250456) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276495052932) (lf 7822284272944942678060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 891803996086911014) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 86871887822876) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 8855446057362144362542) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080992019110232232) (lf 8560181037701221892104) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615582834823) (lf 1080971124227833896) (lf 100615582834823) (lf 100615582834823)) (node (lf 1098979476296204436) (lf 7084306415907579953182) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151174) (lf 8265105220901695832128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 82473304375316) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 13423108168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 7895981175048344272936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 10403020812) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 127555697705016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869319544422404) (lf 3211609) (lf 8707836089169320017990) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 95667712540696) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 954857687458938924) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1044943975603830854) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (node (lf 385065) (lf 94568469331996) (lf 385065) (lf 385065)) (node (lf 16040648847) (lf 7822320306140008218676) (lf 16040648847) (lf 16040648847)) (node (lf 15906726061) (lf 81373255860236) (lf 15906726061) (lf 15906726061))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 783713201681711134) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 13422805064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 8560027921910960783380) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 7896026211044618059816) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 10403037198) (lf 1810645) (lf 1810645)) (node (lf 3359007) (lf 134153707094086) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p35855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228646d88a10c8d48760fd824ca4371a0436e52198dd21c2290bc383049948562198029089d44b60cd912ca41710ec90552138fea20028b9c2a907d921268b98848a42300a48fa46a383e61a8c1b68234a4170124905520f83e61a9411a513d8d5a44f2906c8930c49482e25b845ca3ff215c8ff8232a41320f442c9184a40f10d4350855508d522c64588820a40b43dc42951f3a3e62082901c0050022480629f8353026d47fe447881ea3fb1abc874856f8cb61c922b5c56f0ad617a28fdc6c723f3457c45351f785b208ca8fac4330cee147422751f3907a21642345167886a21542334587887a128c8b345858b0a17742c351f18b5647be2868582a3db147c22751eb8b8a11bc2df51698d1614ec8b450c1887643028e9c36d23a522c641e88b10d8547a68e88854a3cf46ec02a88af23cb01fc3ecc88f0fb1478e0d0806501290e5e35a806908f90e561ca83e1072d478601c878ca3bf19fc36e515383e2454a8e9c1f323a547760bb80090121476e330865523b315cc23e51d7801200140b851d5800a05ca8bdc1f304c208cc8bd807ea3a71a6402e8234a3a3230c3f251cf851a130c04b412f842e04bc1af51cd83721e3c304840f0f4a42bc0ef51cb8c3211bc2bf50f580ea43d28e4c1210c02152a8e3c4b30d021b5a0bcc1791eca06347ee4179831606447b5417582f200440ba51c5875246fa8e1d1c3238a3f041368fdea38b09c413c8fb8a3873ae4758826f1d5947060fc8043044146fe54583af19f546f60788130904b232441251bb8d2e1b1a8dcc68f045146de29a85e8a36b1ba439251b381ae00821bfc37f06f20fb28d8c417071d46be32491ad8c961c928d5c83d116146a634c80610d8e1f063e088a6841707c401682bd0415469e0788136a34b04b41ad51a38142038a8d0c6190bd11e3605080c28f131e2432a878ca1af06f486b85e8a32b046c8ca519f83f6093e35b824ea33b104c87f519b87c610b28ccc371232f2394417c8d7105d117e21d868b08be18042a290a8a32b1804854519385960b4415180c083db106c0f651918f0e1e141c68580a31f0284060518d838206ec06048cd91b623328c5c1fd054600828c4c413084d1f063e0885108d1461e0098664a30b1a94234c43508d1460e21a806108d5460633c820f0ecb1d9440888d1918623428bfc32107d945f60fd86b30cc945ee85e87d2a2f303e42b58516a2ef0a043598067049545d603180a6901b20348b9c8db0fa945c6362823322df42f4453482791b2209a8b6c85111b21f4a8b5c2a105d121b646b886ca2d310ec25c9167807e11728b2c6650eae17a28b1c6a70db11136219844c88cb10d423251619016457e46c8850a2bb45747e882531f814576135825f1f6d456e0f8820aa2b30194048515783f61acc3328015049945563a985e8a2a70ccc337803104194546336848d0d8d029e15080a701c5453e3b7879c819303c409940c5818a001c06450c38832430a8a6c1b9080e04fc0ef45cb8ed61d9c33244e39132226c42141eb837a07aa26ec4dd0b96138a8a5c5630f9e200a09dc79d0f3e1d443428664826b04d4004813a813307e401e868d06a20a1c11340978132001404b5149809211628a3c5150f8b13bc2c047c380061f143e15145814a030a8a1c6290f4e450646f88908fdb235c3f6513f8d02115a89ec1fb07020a0c126513b8cde082a88dc43d223544e629f85bea26f0e4c2c183210a1a04e22a0c5330a8217a289ac0a705be038a899c32907d944c6190839090674474419512f91b2229a855d0ab167e02dc57f512d81e205da41ac8c3106944ae3d18d44a25310ec22f5127887607e40258020a24b448436348bd91b222f2891c4e509d615e42f44e0f9c1e17a2890d11d1151447e347804b08b52136447884ca23b236c406511b8ae6129423e511981e60fb240ac04706aa04da3e5c7cb102902ae0e080aaa22f02d405b8afc9103230c440511584260082883c4ef09da0bba3e8c8090c521f4444e47ffa20e1ffa889c70b05dd44464488628a21f07ec127510d81ee05c2885c0f102e107562fe81d4a2130384177510791c22242882c12b02360082881c117024a0082880c0e121ff0a8417741d38c02074a87ec39b085107b630e81bd01c207b287dc1fb0d72093a87cc1bb03a91f7e46187de916f234c45b50f791b6212287ac6b9049921ce470887290f31fd44494877913621e23e7c7cf10ed43c60dd90f0a1e72134447881290ff168c42488db10fd43c630181d4a1df212446d88a8a1db0a8417550eb8d521b5a370c6490f0d1b7e36f86490dc143a63578786a1cf0f1421350e58782109a871c39921c30f9c17950df83fa07fc1f650dd85420b3286dc1630359436642087f591ba1fd286bc0f903d520a646e8828a1ab10fc22085e8a1a7142c2b150d186864332867c321219b0a841f650cb81fe064a864c11f2151431e1de81b2a18b049c0da50c3837a056c0f550c18d16117285fc80b217b236440b48458fa2211244fc7c1113e191a85dc3bd0102057c0d950b981e2008285bc1bd03d942d6286854aa16720fc858c8e10ffd42be47388079136201a46fc8e111bd42b646f88e1107d42ae05980b518e9074e0dd812103a542a60dd81d2a14f06dc2f883f3039118b60dc860b0802077a315c08d0369171e31685c70c55429637783eb0bd1) (ReplayFast.packedGroup 6 0x1b8e3718714a57b1adc12552bb8552199295cc2db0e294ade2a29128a56b028c15652b384b62222958c41508594abe20a912e8e6f1a9c33e87370db14ab617283cca55717ec3cc52a98fea429a91bc05d246d4a9e1a98546a54b229c951d15f230947ee34b84690cda47ea950c66d0d8d19de33b844ea53f0b5c119529d850a025294dc03f25331a0422d52978d521b7294ac41503cd4a4e20c81e6a5230d8c4415247814a030281ac32301f91cf639e86d6a05b0a14814c06701251b2e35492468d9340b481a825f205118ee365863b0d914a3e30b81e8a51b3ef47df85571f254a2e2a290c0a51301a446e526d9ca217a2871c41721c5496e1f38398a4ab18740f45231a1de48c2928d2310cda00cc45490f7089d490e02c82d70d3208ca918c66d0d894806358847ca3ff016c8c84821904246128f3c68708b54776078913aa38b13440105191a30a1a9416b88208f771eec21751818c2e42da410c859104208ca8bdc73d0dbd40b613a825b205945c6359824aa27705cc0bb8419225f187485b48e18d7211f246ec6ab08f9236e86a926c8fd3060c3f448d98d6e464246bc06b23b92356029917a9197122c8f348c983e24602461c699225d228e334925091371a6492d48998d3a47fa447c1a724012236243925491171cac918488980c2490a443c41f238922160f8913a839306dc0e441db8372076a0f0c1b903c108260f88208841f07c4107420783e2081a106c1f10419072e0db81ca838b06dc0e241c7836e071a228c43308a1078e0dc81e283bf06e40ef41dd8372077211bc1f3046d08be0f9822e88d710d4235423383e608ca118c1f304611ea63c787a88f4b1e3c3d2446d886a11b23d3c78f0f4d211e24691709013211c40447fd908e1ff23f8c8470fe120f644d88988fdf226c3f747db907a1f6a3e4c88f0f91215e44788568fcf223c3f348679192219a42ec8c910b91f7646487dc9057235c41547cd91ba1f323e3c8dd0f8d00de46e803690c72374431474f91c21d3a411c8e1104520b6470882c90bf230c46a44cd91b6133214fc8db053d1efe46c87be8e9f232c3a746479146191a2e9c88d0ba520ee44485d29073222c2e94823910a174a3e6c8870ba5133642f84cc87bf20ec1ef47c790720f7a14fc823053d00de3e6803680071f1c00147bf8f7e000a3e4c7c9000507460dd81d0a447016c9115203834e480a8edc07323b5473e0d491cea41f01849074397887a0e5a8dcc1f92371082e33a820aa2f311048bc518580c246128a9c26f22a5452621d9148a27f10ec89f511b80e6446a89ac06d226907560dd81d481fb06fc07e42ad83fa0ab2125c1fb049509260fd8248839f06ec0e741d78376075a114c1f90451089e0fc8226844707e4111422583f20892123c1fb048d116621d845888fb10f423e432d83fe0cb228bc4410a2d08860fc822083d306f40f441ef837a07ba0f3c1bd03cd116e21d845a88af10ec22b524d8d6a493289ec071227943ee03a90faa23f10ec88f528787ce0f8c1c852858042195c12552798a1a15fa93bc153004147b62469278846b1a640f99277046945de24691eca2e300cc8f6512f84be45c2867c4ad087a15c41cb48178d2e205c89791ba8ff71a1c91a42e5882e433a170c7fb07be226c41d424d8502019c0fd91770d660b84172824ca5070cbc09b528180ce0a0490b4821907a2082928c27524a148de131923690a3175c2bf481783e610d440b8851046a11ac1b0855302ed0936126927f86ea0fb292dc25f24b549f63578784a2e307cc16c872d22e149ee34b87c0a4f300cc8a890ef23d949de8b786c6a3f347e436252758bc61622939c1fb07061adc124521783f6485a938c52524df224c435c8dd10d547b6219866d23d9497621a925ca4db45542f480f90a2d49ae07a85e8a36f150c8db526983e60b74119444f8866113a933c66b0d8d49960f98234a46f07cc34c9236a3ff07cc91182dd23fd093e03881fb071a093a931c69708d14986012818d00fd497e06c8020a4bb155c235525b8e6a1b228fbc1f323ed496605285e8a4af19b4349872d0d89495633591baa42f1adc90b5253858a0fb28d5d1ab0fb5494639886c4a49f212403f524981de060c0a75227834649222bdc57b244d22964108647107a22928ecc07323b114c629885e889fb13f42f4524d887a01cc2be847ca28718248a148d38b322ae245ac8db1169230646988c0a4630aec33984d72461482e352806103e60b64905524b834a492601d8094a4171b9411988c78e2a208441e88c6906f1a0429e920a8fcb238441b83de8faf1f9446187d6a48f1d443c252458cfa1ba439b870888cf10d4233524386c6483a920c1a5247f00ec048487d90a2236443e85a291070184441920ea1eb07ec87a5209833202522a8c53f0b8915362a685d70aa1220e90488208fd303bc28f814f0b461fa441e8882a47b1cf48b1445d887611720e8c60103a148ee35486d8a473178c2ef857e904f209c40b51f38d4a01848f9521b8d5a0a1425d921a8fc323643f0523786c608d291ac43b008a116a919c3530a7e1dc2918c6e50df148be3ac8786a45b03bc0a751d98d5610f425591d8a457195c32c8020a4530ddc1f652278aee17a28b3c7e51186459a912c69d0e29488e34e8468a4430154234438b8eaa0fb21c3c38707160fb290fc37d07d9)) (q (ReplayFast.packedGroup 6 0x36d46ec849124a21b1429188af1bea1f6434694710316379c13d946aa8e301fc07480551bae51be2778deaa8db05040ee514f8bfe453a903c55510fa481aa35c351044551a605c81caa8cf08e41de8296a8cb07f40fd82e88153180405485e8a8c717c49ca5461a1e20104a11545f82ca05ac010545d8c121e3c0db85f10f99516e2c285890a1a1712a2cc50d0b521522a2bc2a705dd515638086fb0cc9514e3b4876d0cc9514620c861b02da07aaa27c6070c123592a26c6550c921dc2a25c5f1285d512620c815b03cd511e30d815d03d1511630d815d03d5510e2f8942f10f2189aa20c5f1285e50fe43c8628a87b1ffc2e3543b8bc6177c2c1543983c250de3ff8626a86b16aca0c543391be42c4207940103c21c2c0658500a4eb186493a8500a863143430c846f0b52472c2c091cd8ee604f48e6542f87f202cc0e5542d8c12182c5d5542b882a1ef290cc73b243150a611c82eca84f142c2c88528a84b180c3cf54238c0642a2817cec5208e099481754218c064322178c61908f21402176c2f107c60bb2a0fc12103a1507611c8394a837455428b541982421522a0bc239250f4a1c175541582c206caa09c5fd21914fde2fd93f6a8231adc124540f8226503628a80fca817104c87354098076024aa03c7b91d4d50160368246a80749344708390a803103c30887a6a7ff0eec8c453fd89a202aa9fdc68904494fe620990e4a6b31a149ac8708a7ef1ee43cf53f581e604da2b7c6550add4fce11d824307954fc63ab8516a7df0e04038910aa7db1d649b451138196444a9f5c68904454df62fc937ca7d308e417553e78f6e10ba9f2c68d0d121e829f1c701228a4e629f0c3dd05620cf29efc0ff0a4d4f7612191b0a7b71f2432346fd8e061bf433253d988061e92962c411258921de43b8562a7af0ee421353d58e1e1e9a9e9c32106b54f46343845c847f08fc1c753cf8bf61e728cbd1970f494f362fe939ea79717f40ea90a9008202ec0898020a79320bc40153bb8bf64eea9e3c68b08b54f163598248a787237c3d353c18e3e0baa9dfc327277b144407e48718ffa21c29ddc7b527394ee616693b785924ed63448226a7670f1404081b2a76308449d693af8f260b2a9d6c21106b14eae2868580a753184c2d78638a74f049c1ad53a580da00829d1c5af08f205842c253a1885e069c9cfc6150c714e76382879ea737185c8615399a2aa1dc29cbc77b1b4d4e5608281c8a7270d749c8c3e705954e3e213938d87c60b2a9c5c12d21514e26209842ca70f14bc2f453858bfa42a29c1c77b0f494e0618f87e4a6fb184c9be4839907213629bfc3c5085d4df62d3863890ef21dc473537b8d1a088a3f5c7f50fd54de62a5854726ef01248f3537588220ecc2135373808e08829b8c13d0ee60e4a7d4c23905d13b2634182229d4f10441dd842a900b1f744024ea59f523a9c030805f1d493a9e7d48ec900ba3a9a7d4c05100a601547d4516d80a61224352807f22da11aa987c67b261d4db6133936ca6df00f41125289895e4a22968c0f1033a0104968536d806a4c8487991f4839b010409c81bb039a17a285cc06b21714dae3528232a6d303cc19652c780da4b1a9b3c61b03d54d9639f86daa49f00a40c8924f23e94d8e0129261109245da33bc5230ced4d8634784b1246914e60368538a6bf1f64457935d8d321b1a9adc69922a14d6632d8770a6af009424792f0a6ab010c11253318d1e4cc2993c047264d4a0e33d9282a6a7186c85b53518cfe0a0c8b1534f84fe089a9a6c47f0dad4d2e3aa832ca693092c172921ca68f01c41c0921ca68b011c3468355044d4d0e43a855ea683011422c533f8cde4c3a99ec68f009644a299dc2ad07d94ce6014807ea66f196c3258770a66b19bc349872d25ee4c3a999c573093e2382998c04b08b915b627285678ada159c2f4411182220832997c2dd259d4cb624e9234a65714f48a453298d0212cc91a528b80924a2a975c4df1073219c41c44fd84fe4baa27cc4f909f947de34f91f6a64f0a243419325869e089a990c33526414c8e33f86d6a64319e41064bf986662fe2969c321072520ce41983b082234b4c08852ed8a3e4bb298fc0f103d54c7634f8232a6371a0c36e5319897a1b7a255c6ab09561b7298bc6b904954c560338094a62706848ac5311a3f211a2987c02d056e456a986c033066608328f1c4c3007a0a2c8f1483b90da20ea985c68d044d4c26190841707254c1e2ea8582a60b192411253038d0612bc35586dca603049c85a52ff82ae03f297ec065033e025297dc28b007a019c97552f98d06089297bd11d11521b128d0c50d23414bd601a867b25e20ccc979c84f0f960832978c51f089d4bbe135848d25d91cf6353873ca5db19ec8ad90f3089d4bae356868325d34874125822705ca0892973c68f044d4b9621392e387c60b32970c03f096a024a96fc68f04494b7692e855710f94b6e032819f011d4b6601e8220a24b454c3379124a5af18642bf52d58c3a07aa969c7df10212ffe1cd839506c62ffa968c53f026d4a8634c92a0a50700d4227820d0a324a0a967c69904ca08ca966c61f0f794b2e029826524c14b26352806105b22082963c2e722e31acc887453985ce45c2298c5390a61497602f925ca58b0eec21352b5858a1bb495a52c3882210a2960c6270f9a224a95fc32106ad) (q (ReplayFast.packedGroup 6 0x176c2f3803b0e561b9440782eb05a6008c16685e10bca0e0c6f1888b116622f438a869d220e49b21c1c72b04a2176c1f485e504d6099c1c184d71bde37646f384c10d5a477c8e78df50a960d7437cc523067231221c1c6730dca06ec57c86f9116622e445d88bd109a1f2c38a8451041e1a4434d810d243a38541c18e1c901f092c180802312f2203c4cb82b90cea456c40588bd188e373c01f8e76988f0b4c1f583e50dca1cac38a869d14d200fc8838e6c94d30fac1f291071b8d203e1f582cd05a60f94177880f14d21b943958bdb1b6a222c4599107117a48946e34bdb807a38a2534cdcf007a395a407c673004606ec15c915b1016203c40988bd116e21346238df31b9e135c01d8af917b629a42284c478dca1cac38a888b0d3a51ba4cbc997009600fc6df49979b8a00f4727497984960c04011899712e625e433a915b101622f41f583e505a603ac6f991070dca1cac38a869d1bd5265e1f583e504960bbc16981bf0382449c0758df3132e441c372872b1bd61a7402a871508d2231642b88c4932f37a4242946e92f303ac6f148c7837e06f40be818b02fe3934710838102e1092e463824b1c511f8630594388497265c46387e104a2392c134826b04961ab46e547e18fc2231c72086e512e61cac33a820b12d7203c45b86f68fc3265c1f582cd0602231c72089730bb617842f385e5214a008c6f18db50cea09a48ad880b217a25e43f08de500a647da3f0c6e50e56378c33a802304d2456c88e88a910161f840f8800b001a0fa46238def0d5a0a0c6f3896b1bd210cc6f8889f0e96199433f86d11bea0d6419a8c4a9be31a74618cdeb09de03a46eb496b9bce378c0f8800b001a0fa402486811bb20d5c33283330e9625ac618889f0e22313a623c6930d8a11fc248848b092637a46f58ded00924ccc47090fb1bb2376c2a9836100a230de0bf922c92f30fac16681c1037a25e45ea49979bbe0c0401f83eb059a231c7208973038206f44cb8c370416203c45b888b01ce038c7024c37807e07040de8e4f09ae30dc16d80e31c01265e01f89971c9e135c623499784a200fc1358253188e135c73989971cb9311e17f8c3694d3021c70d810714d1231e4638e40932f1ab412548c7838206fc8938301007a0fac16686e50e56265c6238de91b6a19cc4638de504961a443568def04ee51c2463c25d118d311e15d947d09ae30dc17f8bda932f011c01e81c1037e449c0118217132e51f415d81bb09ae19cc4458c3715f2311c45c82d9109a1134228810d1c2636e413f84911c31265e128872b0dca00f40e081bf224e37a46da8673118e379413f8def0d2651c2463c2d90d3e014c463823286030fac16681bf07ca07041808e8103f208048938e7b004210f47338df1057651dc6f98de91bd63794a3a82eb0e560b646f7899705161b546da8485131937c61f581bb07ca37c4746923d05d6399416c89910172245a733ce3f07d60b340e081bf1d0207e4010820106020f94a3b82eb1ccd3a0618083eb059a06fc1f281c112e63a0417581fb12fe0082740c9731ccf259c6e685e7037e17840e0891303f6008472ac43d0a0137360e081bd01c525e616d80e31bad25ce4b994731be125ce15b82bb1ca9244e48982db05ae399a489c5e70bc2176c2f28e0305b2383a180c3eb059a06fc1f281c11226373427a82e9060225e40fc91271cf6008421e89731bca375c6f48deb00b2464424184851bde0a2c6da4973857625cc4b3497987ca0fac166891309ea0ba46e681bf03823a0415d897912ce008421d897392e6135c72e82d71c093a066f28dd71bc60b5c15c896692f30fac1668dcd03760aec48880b512e50c0648981bf0382094474082bb12ce0c0473d8e0d12f2008439f897692f31cfc4bc4e7b837e070473d4e8184a23794129825f1bc64be46f74e7b844a07e432780209ceb10042114973837e07044b889730041392e725825304d23702725ce4b04ba36fa706ce0d04d6097c7254e0d9ca6094c7314dcd87d60b340df81c11b9a00846f881f91caa0adc0dd8911016a25c26e6c3eb059a244c7328df1087610f473a8e81005e1a940308dcd1caa0adc33d825322b6202c85e929f09ea38326e6c64f044a39ec744828b1b9939ee1288e65087a3a0403086a5087639d42418e7b10ae11a273dc0610d4a07040de881f248608cc70682d301c5244e0df81c103f600843278e7b1be2244c72a8225247b09f46e6c0eb1b99244e0dd82b7122539ee21d843d28ee0ae433a89731cf637a46f58035247a37bc3988697090609ac97bd2f7110948f62ed843b057225cc73d8de9006a10f46f586750c9e1acc39f89790e6637e43d09351247a4c8c6f38251050a11fc25e915b1b6a37b440980550322479273dc2b90c9e10ec01684d728f639cc39f89790e6639ec91e828528fb03ac6e2547b857210f421d8e6d0cea1cc434b826b110a51e688e88a90d8551de327843d087606eca3b82bb122725cc05a8912a8ef06fc0dd8de91bd6378c339822504a209ec13e827f1bce36d46f780290922015439886970d8a22a445790f70fb2113c03f851902fa062c0998dd8a8eb37cc6f8866907d60b340df83e50382379417582d912ce0ae46f181f9224e00846f4843d1bd6018424188c292cf06fc0e0896712ca0082a39c2b91bc551c60e081bf224e37a4011803d008e) (ReplayFast.packedGroup 6 0x24341f581bf03822454010865d060a1d0c145880e860b377c0e081bf122a008432e843d04960cdc487890d07ca0c1490c87090e8a245c140827d085225446678db7056e394c7268e59090610844de49519b8225ba48bc3eb03760f941758dcd1226245c4b380b913210c166ef81c1037e2454010843d04960cdc487890d0bce0fac2f083e5059209f41438951060a36ec48784f51ced25464a884f501ce382a4a8c43d0bce0fac2f083e51b750c1621e83eb07ca0c141758dcd122625444c64305887a0fac1f2873b09ea0ba418289518906039c703430587ca27744c68305084e26f248ac24b066e243c1f581bb07ca07e40fd865f05921c2490c87430e8a0bac6e6891312ce262c4cf8915131e333c05c8def1be637e4241848d0f4637ac6f690cf1bed243e343803f096a116a486cdc707d60f9448781f903f60b24706894f121a0adc4a88dcd09ea0baa4a8c1fb1bca0f94a328dd705ae254a486c1bb121a07e46f180b912b1243e4a883eb066e243c01e82c90076008c6e78dc717b6377c7188e11056e3874409884d22ee38ec25f8bd912e613bc4adc0e71bfd254619b890f007a373c1358e28921f373c19b81bf03820084487827504d6097c047864f132e38a47158e2d044e0edc90e490f8c9e243c4a8822692ab25cc7184951866e0f94049808f0a0a257c18c8954921f06ec48783eb059225446ef80b912b5374e2408e849b9f38f46e3c3370496179c1f585e107ca19f43a184c10db61a9c35686ab1b75371601e8e7a999f333c6f44dc19c8e10847164db99c52099c7164db78bce17842ed85e51bd60adc9364db5837e070421d803f0041333e15b8e4e98630fac1f281c1037a038c27f82ea92ab43944aa4951837e07044a789510041203e1648708866f30c471e8e6504960fac1f2867d0e860cdc164880f1b6a333c36c827f05d6039c6e68db6999f373c0e081bf224e0fac1f286ad0d561aa44cb8dc105d6084c02382d9263236e46e98dc71b8a17842ed85e51b9215fc2a4851f0aaa333a6e8c6ad1ba13a0628f92069c030f942134dbb85d637342804337849636ec40783369ba30a0c36c4dc38e8636fe33e87090ca61b5a6ddc7430cfa1c2432991c6866f39946da833704950e0e85f91f6866f37146e787430cfa0fac1f285db0bca0e0c6dd8dc105d60b6419b828928d64c9c6e88db90a9e148c61c8cd3061a2fb219bc67d0e8636ec6e082d91b7e1e4c19b4dbf9b860f946ea84290e5e108465b43379b8607e46e285db0bca37446df8e01008e085c6dc854f0a460cdc64c4e018e8619f40df81c1004219743844dbf87d23b2473d804706b536ee3568e008707373c3a1867d1b7e446c74491911d021d0c6df911b056e36ec9108dc307ca3754214872f070536ee2f085e50506485c9a393191ba636ec2c18dc90ab22f7a910cdc31b7e0fa43c98dd106b20cd462651919b7e0adc6e783eb03760f946e082eb05b202d4578511b9b7e1a4435686ab1b82392c6e382d900c24c3c852d0bf04653a267448e81261d3a2633d802f102621349a6844c9ccb092c73292451d113a367468489090a39c2746ce6d091e39f2744cc311c7939966188e651c7938562a98e149d03094436c4e1b87d60f9470d4e658d4e092c374873b07d60b2434483e50db209fc70dc4f505d21c92700c27f0db130c612583eb037e07047328c311c02449c1648e889c0313b470084910916386a700cdc709063712618ce651c02122c0758c309cef039c7024e019c0236d46e78dbf0e5a1a4c337826b28f24cfa700ce65037e07048938e771b6a37142418dc709de380273bc1c1037e449c24880eb1bd139966de8e7701d63992733c04f00a2382488d8dfc9ccb39940e081bf224e37a413b869324ae399c4538deb22be488273bcdbd1cee1cb47408e659cca37ca744c6872431399627a8e649d0303ac6de4e779b7a03ac73b4e79896214ec22b4e7784ee378c3378e671bd61a5c02a93109cd316ac23e4e6789de399607480eb1bad389603088c29c3b09ac99f4e1b89da39b270ac05508d538060738db69beb1ba48be4df1887610f42624de7837e06ec2ed85e502664a9c0984dd984360b226e5c687189712c422d4c4780aa09b46234c4984c2311e0c8807e94d31d0c36b4997837e070491546f98e864c62221c67d0e8612f436b43018e521b0a125ce3f07d60b34180824b101e36f437c803f1c620aec22149739c6e120c71e46f9804636d401f803d007637a44b98de3132e37bc37c86a709821cfc99146f99bb2378c6f485db07d217946fa835d0a9e1be24cbc6730e6209ac442911d115213b46f584830d2e1b12407c0eb1bbd110e26b8c7487071084632424b8602002c00683eb059a179c2f083e50bb61794852824b05d6203c128838304d209dc139899707d217946f18def1bce1a0c35692170885265e075838292f322e4426844c88871994a35875c8707203c12883eb07ca092c17585db0bc2179c2f290a50602002c00683e9070625e4221899704d6099c6e58dc30d5a1a0490b86650eba12cc8ef4979870636d41258e410e561b941698dc5111622cc45e922514d10e0e180803d12e600fc1f582cd07ca092c175880f1c8206ec2f085e50706265c6f4826b04ce39cc7349281227a473c73c8e251ce2160c2ac8afb016a31c21c1c3eb07ca092c180803d12e6)))) (q (q (ReplayFast.packedGroup 6 0x37f62c690d29bf7105c7d44df789c618a26f9c15b08320e3a6f7c3e704220b2a6f6c2eb05de02849d24deb80da467a6f4c0b50395379e02182c7045137963428df49197009c33788ca9bc703cc9a54ddb80a64b3a6ebc4a912cd374e87b911d2505373e02492b69b8f12bc94d4dc5806a19ec2274dc180ca03c40cc81769b7705040a18b9a9b732fd41818c1088d306fc0e084689b6f0ce41064ccf8d0e39e211ac363046930c6336848d11852f6e7188e3b090238da4eec67b006a2772559d18d04952436048809303520a42173c2e71b7a2f6c48645e780c2179a44cc0611131277633b833925e5263601a867b22b50b9e173890da31a0c12410c015230d192e25991e68bc3231c0c591e510250b9e0dd800504960114020864b1c7e0b9c2f08821121a03141578043004605cc71d8e111c524bb4718490d9c7e0b9c2f086ad088520863568005049601142218e8c8bc3178471f82e7104200144c680e91c05178632580050496011417381731c7e08ac02985e11d1a20844c68913121a1f4c85e91f704661a94741490d800a092c020802300fe03a4486818d1c1120863a186e90d4e386a2f0c22b0c9638fc2f082e68bcf1a9441045e1800a179c2f084430d4e14044c6c3eb07ca0bac6e6464b85ce1aac3258e3e918f19ec98647c18d56192e33e8743094e1b5a173ce3f060a0b9c23f87fb1c7a122c248898d1cd911a60fc804300410b9e71e830500ee38fc173843d0c96008c0148027004a257c46384688c970c14173864b087a1f044af8045131b03a42778e048f830c14173864b0f8238fc4638c3101d23812463c6872659192e182864b0f8300148c6464b85ce13b4325866d05ce30c40748e030f82014c461464b85ce10f4182895f008203a432584ef1bf5192e276843d12be010c35c80750cda05cc07487c1118e1a4c39688a9115e494488e87d90a3e192c03f84ef1ccd24360748dfa918f495c3e0c5e70bc2176c2f284ef1c1d192e4638109041911a67278e170d121fa41638229069e0a5a173c30508d20b9c011918c85cf46343258043000a05cc15782e7223a221471442e785ce214c9318e3685cf07040de805500a6013c72f8e0705ce038a325c1bb018911a618281730376192c02a86970f824634062802300860abc72b888522c211a23e0c69702e606ec39687c1231a0314011804500860abc727866f25ed1f0634b805502e61f0492b464b82e606ec741918d131a031401180431cda0abc7289257224222121ccc49d23cd0cde24e911e82e738fc128817315660e643f4824b121a01b419b439984ee09a47294337956605cc13b80e91c1505ce0b982510cfa1d0c91d417382e6094466787e90e6e092c03985e70bc201ac280417382e6094466787e91b7a092c19b8ddb04ba388c03680e71bf90cde12886f9066e0fa41f286ad0732333c128867d0fd2092c002822702e636f43258351264e179435585db0a9636dc1e0933d04ba27726dbc1ad0799192e12e864a866f094419b47e980861fa2667c1731c96094466743378cfa0cda6dac6530e112ace0b98dbc937b058c0d749538332023a3f4c689058e08920b9c7e91c56019c0b98251049637046dc47e982e6096c716417384a217842f2817302fa068c0d4819f137a2acc0fd92171b6a160c66787e911c2254c70f8e371c7638447188e4300be3a023f4c1fb1b6a067c0d481a3037e070423f8089132e008490e843d06c2387c71b8e1100be38c471d85570fd1333e33e86ad066d2ace48b89bd04a213045598092937b0944031806700d2245c2f085e71b6d05ce12885e70bc226f40b9806300ce01a40328e2304be36ea0b9c9bd04a206fc0de824b007202544cb8dc11b8a387c0b98171070a333a6e2c2511c1a4d1c710826b1c4d37061638dc49b77389c6dbc7370a01333e2f085e5095e130c2bf49bd937a2f6e0028ab38072092a48ac1bf038224524dec90f027a09442f085db0bca025c04784bf098212a403385811bce15244ee825f1ce6386473f89bd1d0927762f285db0a92178409e85811cc2397c72e8e13137b155c28f81831565212642492609323063446541118cf20ce408844ab851212aa4c7d0bf22b52636022918c93170fac0dd81c1018203144b9c043059525be242846892cf00e4049495f837e07040fd80750041256e30881e092b319a413286c492ab42cc211495180ea4c5a48bce3d04be38aa486c25d04ee398a451d1ab1145192e1398e5a866f1d0c36c43058496377c07380eb1bfe018c6de424b84960cdc487890d060a11fc26084a90c9609f46ef8e311c7a38dc71580e70cda38946ff84f51c81192e1258337121e243418284c108fe09446ef895901ce13d46ff430584960fac19b8305007a0b243259219121e243412883e51bbe245c17782eb09de0a144aa89588c97092c19b890f121a0c1401e82510cfa192c39d895112b338f46ef8e29266a39024a8c24b066e19f4487895509de256c6ef464b84961a1433e864b0c920cdc182890f121a176c284879d0c6e377c01d803d04a20fac1f28917220e257c4a88e1a92a725644a98483091a39f24afc03b007a09441f583e505d62546140895092b339b473984871ce1254e6e98e7e92a338f47148e371c2238c471d8e2d09064bd248bcdcd12b50c160df81c1060a2456327865100410c161258337121e) (ReplayFast.packedGroup 6 0x376211fc40f047d1c664ae87189bb33764047550786420e3aa82c1831d41540e16183ecaa03030416454ff83d601ac85b54fd825202f40e754fb8076073aa7cc039011d53de2ea85d90a0147168e28500a9eb029c8d182cca9e70f9c16454f1884e35a2a58c03901213b3ea588ecea9df01e41d38eb0a9db018ca74808ea9d7018c04994e9800e038aa73c4c10dbd53968eb8065011d538e1b68fc8a9c3183c2078e27029251eaa6fc40b215d5376a6e826d04c23edaa6eceaf04aa3ab2a6dd4db04c6098475c54db9fa209e475754d9a00e4024394900486930d241f654d7898e137a52ec065011e086c52e54d5843604a41ab54d380720b22a68c06b014d08fe15082e921da032c385823f12b5533e12282eaa99b105421354cb85de0ba4359935180ce487238cc7030e321c749a854c9882a10aaa63c00f01815316033919ea2e3019c8b850af8e1e4c4411fd0af280105a60b4823ea9870a8488451b988364332381c7032371442620d9108a98302f416450d38b22434aa5fc13d03d552f66bd859d1b354a6e300929aa97718448a654b9a4e64f1487d8247280a52de0389274a96b504487d8247296701c42c254b19d8e09647784a9387fa0e942114a5d80760d5a1d7ca5d075e0e946004a5d95260e8c52e54af87ce0d72a56cac1075e309a5a8d42116a152ae15087050f4252a61a882ca96a32d4497451098e3e4422a45c7731c6d2d461898b510786309a5a8c3191b62522c9c5929f16a21bc41f982e71b1a0b946f48d3b0fe61fd442094a311be100c71384231b463884a3b8bc8a9170c4ca458c26a94f46cc85b54a58f7a3fa2a51c7af1b5937be3828deea94305740d7549f8c322382a4ec12706bd526e3b9870b0f51481e9038356a93308441685497876e26f2a4ac3191b5d524e3d0945329230aa49b1548f8f2a4354a29548d90821fd4a4142cf87c60b3aa45c2110e0a464c6f7948982460d5aa43c3f31bd152161898c26a9072d4c6f48d8ea14b0174852526380c601ac0d648e9a4c623a2a40c16108ea1612a3fc44509b951f671b947ba15e077a9b8ce3726e2077a889d4012226256aa3bc15d1c3d51d615283eca6231844988527782b249daa39c06301254e569ca8cdea8e3054c9de51b381ba46caa37c1b5035e019404951c98b5614348e4546d86063382a35c40b03c1497e06f925ea8d306fc19190cc81ab036c06a54658436048c1af54358436463aa0cc5911b354fbe08c812900414ba61878c88a3cb46e497446d58daa47929f0cd3d074a2b029eac15b1c3d4a0636a9280a74b1ba4165539581a62f229c5c3030632337a9c1c3e707d64aea06ac0d500414dae328864f07ce0a9c1ad8359008e04540104e55887e395286bc1eb21ae05da3aec3250eb9283e02382248fdf1fbc4214a0d941a283c3325363899e1bba974c2a121da0bbc86e82cb03f60284036898b0422086c97490cd0cae4d6e1918020a6a3433486f83250cc94d3e3f4835ca69b0c4c1878be0a66b0bac99a82eea577437c95d83ec973310041fe8b98a67f0c0c1878c3ca65b0ffc996521780da485a99ac06d24394cce87c90a900821e32997c21105254cb61fe8ca6a62f0c941f6531181a607820edc14903b536065a18de91b011e2e32686490f154c36903835ca5ef0fb486f82a50cc94bce03c8ac0a5e325548a652ef808a44a2976c31306062fc296fc067048d434615082e721a20b22967c319061e321a965ce4705c94ade16592a786860fb294fc30306324a0c66f821123614a6e09681d6a5070c4c18c8c249c97180472552818472023414b526d8a1e151a931c845084516de2db9418a48b183c0f052438fea37a291ec41907d948ee1088def06ad48b60a4922b8c1e077a912c2111bde0d72910c219053148468d582eaa40f0f9c16751fb8e2e1c6c33251e5811a471e1088298a37308748d8c2a1059546ae38c871d0cc9450e3c79142a323104c21449598d322562054c1bb015131260298c48988f1224623518d87ea4f828c3c48d26c545de01a92eea297120c8fd51278d16115a88dc40d27a937f63038dfc9b6f19e46db496f80aa25ba883c50d2869433e307946c9f530fdc9ca4e8984c64d6a742c49325953a0e13593349d03014c9974e7f80664bc23c8c059253d1d3e3c8874e853f07d414f44cd886e133273ec3f91ca538de3088e369c4f10247134dd780d2375a73dc06126d539e624792108cef00cc33b4e7783364fba739c601271539c6341934e9cdb097c9214e67882a4602395c72b0d3a0b6c37287149c3f187470f4de78d12379a6f1c34d1bc5373e3458dce92bf10f44af4e6580964b7a731c6030f39398625d929a91c301d44704e5f809646e272dc40f2162237c72d4e5d882a511272dc6111c6e077c3b9813d0b05396611e90ec9caf17bc3144e538bee51a2728c5f708464364a344e4fa23e1fec1644e4da1f251840614e4ba15243e405091049c8304ac0eb4e37881e1e92715c1270ede0d6a714c2392361389e30693829c4717d4a174e218c2242c446f81df06ce1e926f4c5f71bd1387e20d80e103dd386e35a857708f938663d886090c4d385e09f862c9c27181c2f886269c1f05b49494e0da296077a705c60f0282077a704c5950b8d381e305878f0f5a18a48a188910e1642c48ce80cb03c138163db842c9c07189c6ffd1410f49)) (q (ReplayFast.packedGroup 6 0x1c2c87142f38e160bca6c6cb53184e0fe4ad087b70f564bb420981ed06222f246c68daf1ca65654a9d87f2ab471d443c355a1a7124bb2acfc1ed25d956662089598867b1d7c19e559d8ea251343c3559b882a3812941d283194e10246715599877210aaacbc23921c5565620983b92b2a1eac2145595882e08e41dc9595100e239c71b94010ee61c2c94355958772103c308895b03be564e065813d2b1f563c6fd559185d60ef4ac7c3e71c51546ea8d87f6ab1b0c9c714558b905a1f9414d8e1f01c204f4174822b06dd4666204877b2332389aac4cac1074234f2ac3c24305d1561619383ecab071a0c1135371a162237c9b883e722250cf6100833ca3e3058c30c91f0ab030fdc2fa810d039155fe1fe8422a227103c889557d807604c2916c407245955ee3fa81c8a5cf012c973433b8fee20ac19d53c98292183c1b893c903bd55e6abc8ced07523472abcc39f074633e2abbc0090022023aabac2cd059655ce021930aaae312a42c0556f8032002c06047198e323f7aab6c04300820d5aab5cd3d2ad336c4ab2c77b1b4930969098e7c82e730940b98c3da5d235a2612cc3d02e6559cab283bf1849559e2098e04aacb462461e5563854e3932ab0c4451e11557e30e90d4a70714042378508a213187486a91088dd71bac280510988364424967823d270555760648224aab7003c00280c2aab317a42bc88daa913085ca44555786d61fca710c4091c421fcaaaac611081e077aaa9c76f0bfe1e82aa8c40f1c41256e207895aaa9f089401e8356a97b52f4560554d884642cca5d52cf81c254326b3d2cf18c60c446b3554b8e16032c176554986163032aa3c07105d9551615393fcaa8707f40fd82eaaa83090c9ee806b05d954be92f952eaa7f133c8d0553da7920dba112c35729de0892a9dcd3b1b5e0dac5e45539847a0bb2a9bc77b0f5154d639087230cc90dae46f836b0e1650021b5c78f080e06e485888df12b60dac06587e505360bbaa99d04d05d954c606293fcaa5f0bb4a2b824300410dae20486111c6e0dac0ef4c25aa5e2f841888c24aa5f0c2c18b8c86a95352a41774ead9d723abc12c8eacaa5b17642688e4caa57171478655298e8a1e82912d2251cc5549e378879aaa4b14342a7854b0b521feaa91c5150bd1529e30e90d5294d46963b791a4aa43200ca8dc7ed032554463af80ff284d53c65c18ce314f652ec65353718c22103c85888df26e153be1ab868d06b5536e3b98588a67f218c43584db0ba214920b4c41902d148f6190923ca65b4cfc9968cb4a98f064c07f9422a95b16c42845495900e0f7aa42c59d088a14942e884d8a7c30a4414c8067221d4cb618182f918c54bce0358170a55b4ab46b452ed99c20be4644529f882a42da941c405081a34fa8bec61d218530f661e82f919c1413635b8786987b05cc6444b51881610345e643afa9b641347584347861630f20b9c3470c0605cc3d08705253e398a0b9c347244a0ebc108917d23621e4c382834703760b940b98d6916a24f84976517da2fa4a0a94fc1730f7945f6a36834722fa48961a99422a2fb1c148be4347868e521438290cd863236b254dc7bd229d0d1e1d78347153537be65a83071acd2a6e10892251c1a52621a3cb53253e37bc37882e705ca1e4c382876f02e64bcc6b493e125da0d1c86683fb255a2a6a976cfe9255b528ca4a529f9bde1c14941c173271635a26f7c3af042246c46f7517d875e084416583e329e137bea42929f290a0ebc6f783b5265a0e6c3b687690ede4bcc10894990596464c0fe82a5001a00e4a2986cd052645f43a487ab16a62a6e1f98a9b21b343642114defa90a0ebc94f82111bde52641ab8e0d8082464a6c0c50b0c1e38323f5c7eb032d25762fa895c95370fcc54d85f51b0147968d18005231d0ebe97692f3075e05cc8f286f105ce4ab28f2d2ed05424bcc1d781732a06105c1e64e2da9f200e4a634aab8c06508c1a987a082b3056492a4a9b87e636040e48de9020e2aaa52ec5f507e6257608381c88e3309647e443af82e64bb452e92f312ba0ebc1728e2d1b7a09cca568c0c875f4bb452e92f312ba05cc54d83af1c5a4a0c18987050e32479254dcc0d153653bc68e495d85422574a84c06300ce0ba2a54c723243a0ba2a42c1731ad1297697683e10836105c979948502e6303454d8d1d14ba2e9a979c17316a235a20afc15f27b94bb60b9915686970f9c1a582caa2af4bb460682ff196905ce0b983bf084e0efc1f083e3276210ba868c7b70e0a37669c6842882e7309ca8494a908260a84a8186ff0e0e1bc49c487b7076605cc8668343064a37648b1915722b93766a8494a908260a84a8186f102e643449c487b707660f04175919d2a3601b4a7c92f31bb1540e95b82cb0bb60d443d054a9984e52a4a8852538c06398ca128353068e494c0eb43438686540aa54ce052a120f8c21294a90e0a5442a54d4a90f3554268c49508aa3f086ca60551b85421ab4a8d9334aa3b086ca69551ba2c61cdc10e82caaa331acc39255178eda1c1c3cd547d8ee604f4a3e55158f6e1c143a45513816a071aa88c2ff062e337a52ec079027e0e9c7cb8a5d1d61177e2ef950f817602aaa86c71f05d9413613b825d2099542e8d99254a6c71bf49b18664aa13309c17f8ce0a8f7103c308947b2801376675c90cd04d60d0c756495da9f2) (q (ReplayFast.packedGroup 6 0x3a3ab22d5f32c25590ea4c8211236247928fccff91d6e401c80490051fda1a74245896f0cd209dc8fc564180d200f4049563f8ffe077ab1ec60b286e077a628c03d28e52c66628944316310d3e0d6834f036558ee0918115236558e6b1c963b04b209c4765563b9d8609948155639a07e3b9412b9050ac6f29842cf8c16a61b0114024930cac3757dc55e858d15712df6b0d8b7cac07580c6b1563588fa195428b56338d0619fc8c982d105960104a574d778b36167c6bb563182ba16c42c0562f80d601b4a83562da87258ae189830f16b5589628691a109ca16025eacbd52c494d6e86f935b07d93f4e16d82d71fa558a641e862896fb2dbc17c8b7cac4f0a6414b821721f614042ec914503ad5896b1282ff05f22f5ab12cc3306162fa282ac2db05ae4152b11c5052c255886b0c961f94aa166c5df4ca399461f82b0ecbc50b1a2efa651d4390816101c6514b5f96be0c0c1898b5c96bf2df417f8b5eac370c3c1818b68ac33182c2009604ac2f0c3c5bb560fac1e2d7ab0aceb701d63c32b09cd5b0b323522b08c3a31735583e1858b6eac1b2a742cd8d5aac1730d42cf8a64ac13102c3f056078c16181c5e256058fa20782b01c58d1ab5580627485e8abff57dcafd54398c161004a1c55fd8bc61402afdcabd0b262a92afcc83d0b8d57de2ca859b1b2d57d62228ed497ab0c3c181831317a957ce1898db8abe301ec24b55ef860657b61878c408abf181c2af55eb8b2a358aaf4c011000a04e2af3c6610c9e1dc2af2c40308022f32af1c411085957862ff85cb0f3946b68b186a72359577e18f9394abbb0fb41ba82e8a20f180488345e180521782aedc07f101a456aaecc60121f1575e1dc83bf0659573eadc95cf0cc953a603194e9012155e6038910ea5e757449794c0daaf230045fd839d1819530610994c0abab18042a44389817a04740e740f7871203daae9d30b044e1a243cd408f807a023aae8c0170022038a8b2d0d522c9573e410801b01c503de07b95cd8eb20cb29e4c4072791572e06f82ecab9317fc3cf5211a846044c9089448ab8f091c96f8071035557162ff8546ab1b0554ac654bf8c3a52fa9fad3f5215146660a49198ab87058403181b2ab830ea46b44e418c0202f472055ab881a42bc5e554f180e2443296ac41525a90a6e14d8daca8fb075c9a282c8829b10240a6429b85360c5c6135311881a4c425a1c10516854dc620b9370a8af4dec9f5879aa59f02b487850cd8ebe549a32dc65b0e110a6e12890cd05350cfe1f7833ea507186472d5211a8c20352452c1f3114a08c269dd0f128c239343c69456994f144c2f44b518c0246821b7d55b29610b5616a836e82b346cc0ac802085372d4414d8d68856708e4967429b82e6345415995992562398ca1286850e0a52546539191073606ec2098bcb28fa34f4560813f063e06e486f8c891b6228541fa878f2976200440187c7105e0a6c1b783ed04561d549084ca782e634545e58ca71a764a0aa4ac3c527cd4a0e64582f919c534ee18f81b925061e3c69d880119124e546704ca798aa0be4653547d880e103c69f5395853a0fd43e35383897e490269dd283262253c25a8d47d1ad20acca128e6302e62d4437f95991a261a140dd84130542437cad583ed0eaa199411e953521d9344e6898dac96a3398ca1286032b322d4420981730d0a06ec38486e9055245cc1778de32696075c004878c96a356646d88b511a270c1c6704cdf8c324e0a643c3a1067d2f260038017026d2d460b98d131a760c7c3c78173190e337c9ca8d1317920fd414e8b5112b606e4a4a55bfa846518409b547da56235a26d7c0cb1b5d0e4620b8239081e1844714947d072156aead583ecab7b1a2c3b855bb842a0a42adcc0190026038aadac4ef1fb556be1d08370a70310149c0433b87ee041419d8fa8a91b010409842b3856636c2a41c75b0a2a0cb29ebc7052aea1e6a159cc2727ae0acc0b994832b5e56d4adc8d671ad2345420183ef291a108aadcc23f1795359e6b48d671a795536207954cab6f0ca41c8423f8472105c11f55b58f564ab438290dd2362084c8c7871f0e9209fc17655b38472105c87655b189520242ab2d5651a7956be0f693d6ab5b0cac1f655ab8cc2007c196559f802e00240605589802e0302a41d3d7056656245a993890f56104c0b98d1505420fdc5e591130fe6520a889d0b111be444aac4d58916a5562e070919cab1305ccac48d14aa1b0294a86558987ee520c15993d7037a104c15083ed2a6e0c743f9940b2b120fdc0db84130f1e34f4204958aaa6f0a840708dfaa7af36c45a98ce12b3e05cc5a893d71a2a4c4440087f507ee520a9ebd59f1795054620893d6829b1834a9b400182a200040a6559f99c2567c1818d68ab5317fc28685ab09f21602ad3c70505952d0e0848b42ab4b0eac86c8fa8ab4307e40fd8290ab3f338495887b72a770c1c6d6550d84260302976c0390181439e20a90e69ca7050c8cc4d8d864e0e4a159c2b31911359e1ce8d1485e742c446f895b2802032c17942b3984e2d4c6c692ed02e606dc1fc80b32a1a03140f68de11ace0c3c5d38cf91aa234742038e53063e1fcc85887e505660ac47888f030e0235ac114895b007a03a4747550d87f2363497682391ace567c1878ba71aa2394c3f990b12a1a256c6b5550d819654326d7c13d0ee6) (ReplayFast.packedGroup 6 0x4d8c1da829303f61ae4a4990faa6c70d4c55580c526c606b4039824b2ab14d8e21e96852d0611dc4ef949314b54c363d08603018a5a0c279d64709e51bbe72682ab0ddd085e3a08216a4431d748845145a61a1162884c665054a4d8a10bc129042e187c282910914ee59fa884c21714ee04a430e929f0a0a04a430e8e55042e1c14b139679244214042688747238e530cb149109228a4e441685629acae2facaffd35b2c1d45160fc821b2289488609482170e8e1414b1391c703da4884176964505da57fab13c2170e0a04a430e96270a0217643d0835105960f8c85b560f9daa583c7725627842e1c1428281290c3a1d1c0f69221216e0f8c16582112c8a57fe6dc96771dca097c76554cd8c9211f210bd5fb0e8a085aa47d62911cd37fe6ff8628a7874f0c448541b87c20d62884c11f0369085ea6695ff0e8e0a5cb2887410a0a18740de81290c3e44240f69221042e14042e285bb0bb2133c0ae948f0d6e49d210bc0c50532085c14b96510c3a3954910850109a24514b439254a44343ec70788e0a28b176426887a124ee0d540d851098e8e0a6410b92210e8218740de86030f421da41aa910903ae589cb3e91451c1e506aa66d5ff299a5a02b2bd6372c360ebc70794b4abff1d04094861d253e2aac094861d018a3954393861f03da5a041e183b5216e49541f193fd0a0a1d1cb3f96870526093c87d85012cae178c2bf95fead0f07e410b945f2d0b301cb41cf0d01ce3d1aa47d48f0f415a060f68bd4acff1714a2385baacfb005c00480c2acd707e4b355435859650d4166566f8c061e82094c7410251597eb2f86030882599ab21c4032285316e0368c5aa723030410d93912ad9582e2078bf6825304a4afdc7452aa548f6b059636a0d706f491e4e5187f2394253bc7052aa5296e5f5859f0b32296c17f8a7682531edc09441dd8c1218a2094c1dd0e0a1eac094942120d6590cb30966f0b1657eab30c0d90542598486e566fa9ea038c035834f232541ae30f812928420774382850501ae41ac2dd944507c60b34b30c2cb00860302835c0e10a0a0774094906b01ae5084382874709de1c9cb229656a8cb086ca32834b06ad588622086610cae1e1c2c4561587e6072a9add35b20e6121483e412983ba187c382850501961eac39385c52cc204a4b36874709de5884b0a80a12cad04a638287270c0604a4a118aab0f420d5416582a1014e44d4037828f2c8a1d1c8fc566183ba187c38281bd0c3a035c06e966f2cc2038428285c50e4e1d1c2779657238e5912b37c60328461e8486a93ef06aa59ae0fe82caacc3077430f8705155659b41cd80d701c214142e287ab0e4e1d1c27796572bfe584cb2294510606526458680ad07e6072c3fa8841084655fc2018caaacaf58548fc8045018158ae9ad8ed52c1f120c76e535b891612448364caf8bde17b46a64c138bde17b46624b7dac56583a49bc6f105cd07762829657182641aca1087b701961eac39387450e8e0774279d66d2c265864b0b41dd818a0f0c14b806d04960a6410b913509de13ccb3696790196187c2e391f9112616ec3fa8b7d01b2519c171823d26b64c5c3c384412cd6162409e81dd126e100cb374b7d8b8e224c3fa8891216232bc5be562d80aa452a835c61d2186037407081bd078659443a382970532443c10b865720d54bfe28a92fe8faf1f5c0a54af7ac5a2bdc1818af0ac5b0c3c17c8b02a57b1fd444985c69827595c28287b701961eaca10966d1826584cb0c8bd501c2585a609d66d01962f54070962d1826583cb30966498b7501495e92d29827171c44b87dd112242c40768c5b182658b418785ed17b9304e609895b2c1d316e189830b00fa316ab30c40f0fc1541e0b19506acaf598430f85050b8a032c3d587472cfa0a6410b878d0f6e43c4b369656acfb187c28285c50f6e59cc06296152cf758dc1899612acf3447c22b91490d160d7ab30c61f2cc20efc28285c501961eacb39966d018a595eb0a96132c32587c0709656acc31edcb30567784ba09dc828560b85fe0c2cb05412982521162b3ac68108b9598630f85050b8a032c3d583cd2cc21d14555966d018a5144b0a9621ac42584ab30c61f0a0a171460384f30e8a13a4b3080c52c295986301941b00120464b305673a1e251843c6437388120dca8cbc77b1ac50dce8cb8372ace30fcc1f88afeaccb2cc405a8d56a0d758ecb3281aa9f5f3ebc835836d209559be5bc942f15c159b62f885ef0bda2cda986c04b261927ae2f785ed13d559ae3f08946acd336ac2c68da0accf514c3d04e038c12380a094c129008a073ab32c0d724ee079486f56638016086ca8182a528a64e4ab30c78d03ad506e0dd965f0c06506c3d0565f8376597630185e8acb7093c2bf565183f25942b2cc0b51595077630587d103b9595e18783032c155956187830312c92dbe5b78e7d15a54dbe344936ea5ff0c8c97f54378c1650dc0ee565385a20b2c8c983e72ad957ee2e388930fea224485880cb16be32be30581e107a210042058caf1bd22c0a9c3c30f17c9301eafd85950b3e35e2071c007000a038a29bc537270d2fae5f5831305fe32b25f5cbeb0606301a4ffcd5518ce39f459749df93be16644ff565183f60a3ab27c7f51cf959367dc82bd1fc1592e3438456a5df1a1c977564980760d72b08cba92c222d92b23c0e901ce))))) (q (q (q (ReplayFast.packedGroup 6 0x101caac4bdba5223f9a221c6150bd110fe21e843b087e5a245ed443f888610fc22086312d0b18d42f44443ad0a10f480184812d12403a1c1c47f0cae193c21e83832d1e400a1c1d69108fe12142409693201e3b0432786570dba1b5c2218251051a0a2c142873f203a3fa47e38fd7204219cc1c1569388fe195c327968e870700d4030838323e95a4623f86570c9e10ec7fb968f8e8e1b5ab46c1071ed5541e23f86570c9e1b5a0fbc3b72a0d07d60fa81f70f8d5a16b42843b0c6218d471890d4ad17100c21156898c6e391cb43c62f0c664352b42c43b1fed55062918450a4ff19d4aa0437b86f649fab41c6e90dda0bba6dac6491b69489e1b282d90461227e03392268e27014438947778cde1b12389c027030a09b403f4237917a42f434e81f300c20b6444f91f7046e1c4c1288777252e3baab40cee504d63b0a9d3c76f274d430601f90c0805f19cc0174ff39fe63e6c2ac90009fe7155c2aa8fa49ee73fcc7b3851d1ee53fce290851f1fe559fe2a493c70a9559ee80282751fb947a633a91f488db052c8f4846caca71afc5e754038bf6500a8fac2b904ce456a8a8c1a90129254e0328952a1df47d48779150805f00bcb29567983124b726e0c3610aa637024b7c69712dd59de02a8025031601fa992c04726494d9635393648db71d0c36d5663916239b2b2fc051030a4ce293dd27b1119595e33684912429349e69383a51a91594e26b844ca673124499c43018cd20c0246bc3a51ad912b625685730342235ab22c6a504a61e4485f898cac6f0ae48ad4f1d85723c72b14c067007a09f404956098d1642d2afdc7b127b1576e33684832375571e35386b3052556b6470958d89ca4682a8dc7b11c32138cabf495d820e546c4ae55738e1e450aaa2c617082a07aa107c0310cf2083a087c18101de00cc0875541857209a4aed551386a255ca904c06500764822406c80d2641540e1f483e5071d1d8e27a90968c7f18fc3b1482780c20b648fb831b904e0c6a8c1c063012125e63529182918b135c017897911151cae462872aa9573ee47e482571d61528e01a820ea91f523c9ec51418c161eb431491411c6d52462f185d90a8d51c630993aaa8d757a4a044dff8c1237faa32c1c728c721e431254278bda181ca13926f0c4950ce09f84072c79500e3dc879ca16b17e42d390b49ca70c7c72953c38f7210b29d3c321076e4e9a9b5c4e30b8d4bfe1fb81c883c7103c0f15285881a380a940c5f72a2516de30085b6a48f1ec4a515221877a4a02465c2711195311e0138c4683b7101c0ed51f9877a56328e3c11728e136de0188db69ba319fc6e851c587ee518a862c0d92a891c86390949087d70fac17386f10599205e03088169c0f103c7034dedaa8637b282ac61128652ffe09e8bfe9eb301cca014f538c9e1b72279c3f309e539560df95ac994718245e94c078c124f0c3134aab94de165464149fba0aa3d4c16c8f5893b718243058b6693b327ec4ed858d13b127ee2c9859913f5296e0fd928489e743640e5421d822a4bfa094c7410251085e0699608833b100470541298252087430f85050e8a554c2e24129833a0f0410b861f28420edc1e1821d034e1d1c2c581290f5614143a285c72aa622442dd88df1556296c20e9503054652e430c8e552aa659b49c882c101824574b318b6508ee1aec651877309e5296e17694ab21ea53da0cec747025206748e39421155506763db82170c3e50843a3821d02521eac28287452aa616ecb36819d17aa594c52d816303560d543d094f712a215c41ca4a5b8b16296c1d78b651946034c5fa4a5ba1f6296a0cec6191caa0bb4a4881fb033a0c8420b816307261e0c3c0954105de514c9b58664833b0bb40fd94910c323954a1090f529ee599c35b9275033a4714a328aab818a4e4252dd5c72822067493a476d81a651aa279c0d31c6e2fda10ec7b70e821db4279821702521d14b358a5b218a06d40d98123023e464cb36821d06aa4d8c09e87ab2bf61e8430c85d729ee395423b857d2441296e279850502521d1c3b69363238e58dc53b83132c19245e20e83ec8edb1d0409489170a0a2aac10b95fd0eda0ecc1e09363180e4e4430c85810a02475c923476d89e6245c09487452bfa53dc3a385050e4e29dc3d094ab06a21db4168923523f2296c1e1964494b7586c52d86190afe16041278292922f1d0427981290a0a245c1e083c3076e43d453b82ed2c8a4d8a48bc5050e8e13cc094962907660efc21290f526c658dc9c8915d122e0b0495356298a0a1d1c279812914ee1c14b1483b504220a4c8d890faac5359ec9b14aab89e61c1455551c58c324bfc8e246ef8c321602279c6ef09e606d408f80c502524e428e2c1611caa4712afec5dd2bf9589e039847cabf75874b349607081e5566b1f8628aa5b182ca1f5493912618a29c8d6471d3203ac77e46efabf61d04377523daab643e24efc60328460d543d046ef842e1eac91e961f0c16141498686ef2cda031431488912162591c4ad46efa47a14143a281292c3618644ef952d0a0211dcb2f86030ddd4c36564859f1afd48f6094936289e757ec3a0821702521c9c91e85050e8a1d1c3db94f70f561e843b684571556031427991f8a47b1d1410b81290a0a1d1c98683c107660efc87a82ed247a4d8e75b80e91e8d4c3627284eb087a1eac98683510f2a) (ReplayFast.packedGroup 6 0x5a764c1969d142a5a8c4968a290c1217c431488930fea512c4bf56ad818643c2505c6090c0e282ab51ca1f0f5a28a2b1cc1a9033e1612859c7ab2711231633988c493cf24042cd8a0285bf0b7c1bd498394d218cc9fb86f114d218bc17390d489e326e4514877b1411005600a8a150a0e13c2498c9f7016a24c24abc7b12c850e0e09b81d6802b13c43a08957002a14141c189e6802b005427887410e7642cc4ab870b2c86260c8a1538d8baa1622921c3c1085d42cea1289209d974e342164ab38a0a279a52dc4092285288e95e91c493b302d44eac59b1d95255e00a823793a21ec4514401589e21cec39f874114461414217879f0bfe1e6c30f8657003e005400686610036275452d80932bce0ecc1e083510b8a1e1c11b92d713b2255a511d56709e127561df95e693130f04a644983881a1c7c4c4493bac9e188a32ece630a7e508a278c98309e219743198ab321a9242e08392808cbb2854278890b0cba195c392893b1429242e834890a929b1824305894c9307260c27890689307197432b872514d22854485893b92761eb450f493b8f56288c9c489d49217006c00680c10cba195c39281ed0e16242c4a6893113ee182c72b80b51126377c78c87f509e239f486a89830f2e4372485c9210c12450c31483d1081e224c4859243127537c62f896a2833b06748598e7492bb0fcc4ae49d9ac7237c44ec56ab8bd624840dd90d4ad53518cac04d81829236021c1c43b07063fda492c5f10bda2492b53c5950ffe067211bc47f0b8a08dab52c4e30845593eb278892ab935a5c38295c92bcd5a8e312887923891ffe3ff8624924317c42f78920ad4324042ca8a08ad3f1edca1287052d3b180c00d8e4cac4310f430d815d28a25882b4dc61d20d15a66301969328495a5e382879aad271c147264871ab0221c4294568f9ee63daab1bc5ff2c631edc9ce55d585420deaaacc7052361541e3db914ea9bb0efc21754ab8e0a5092a32c43b08825752961c3b325854e3e21d84410ede17fc2a7535b9fd615747fa53539fb63ac42458fdea417121475c51f58f7a0a6a8b5c61b2c61425621d844120df17fc2a450698376180c86a506786420ecc1ad438f86420ecc208838e870710f4801838309064062830c13d0ee61612828d4dd2955410e30495fa9d97041ca324ab3802a00345594a698a06193a4e4cff31f391eee135825320a11d8e88782928c9f278c11bc2371d9611fc32b864f0ec6410c3dd47638ec6272453442378ec608dc746ca150b3e240211bc76314d2120411b843b003628542cc8a0303a624b497689f3016a3c226ecc41526a529a623f86570c9e37645348ecb1d1a376482195070e8e46447aac99d05f225fa746cdd920863a349c78eca9d1b376411b828b1d1937667aa8dd89d973b2c4e8504b882645aa7aac763091a3d523ddc7bb0dad3b2e3b19061090e412c765847f0cae193c21d968f1fdd418621d904b087a3faa825cecb0f561d8c240848d087a0e0c7fd5043846e0a348214ecb9d96410e23f8237002a00340494f55887a3fea765c763046e10f47aa828d208612047655043887a10ec7f784871fd53d567aa8763087a10ec80184811fed40ce2fe86389eab1d8c21e84211fb610ec2408fd88ceb19d4b1b4ecb891a3fea6ecc43d08763faa4e4c43b0902121c7f74763a3ea41bc128823708763b2caac828b050a0a343b190612096419c81996912c5601844058f55217a47dc8344763ad2641bc11b9559051a0a2c76591f504a24d6c3b19041208a1ccc21089c90e7e482c82149c9885e27223b1d1f526b60184b49906f1d96094421d8dd920ee4254b48962b10163d6c85e91f70ec53766b49906f046e5564146828b1d961084b4b82b913a237644bf569788424d6cb49906f046e55641468ecb08fe195c32786d713a21cfc8c8909305b226729add693046e41bcaac828520b21084146935aa0d313d48345693ad265562b48c2b9131958ae15c9644ac1f17548544ecb9d96583c3a19004ac1f3b2ca839004aab34014765d1f508763b2a9adc42f13a10c063498300a3eb10f47fc506f887a3fe423f86570c9e1b7421d8f53a00a3b2e2418fec9d870adc7974e8d88fe195c7a94237846e3a326e4c9d513921ec451149d58f66275211bc43b087a08dc749847f0cae193c36b8237087a10ec74987470e8655646e44e93a6b61224249848f20dd08deb1582370e8e5a44b074237ac56556411b96910e86372650a85992b92280a11bc43d087658ac393847f0cae193c2188015001a006c6e48ed51dba583c3a1873f0dba50947738ee90ce61b94b4b8ed123ea3b0c27e8ecb046e22cc44580c11d2547d63398035057225ac8fa56978dca10ec76a8673087a3b74327843105060a247658ec3046e0ae445986f6ad2310f421d96971daf12042438ed6ac1f10f421d960eab8b10ec22095c493ab1eb44ea562b8c9e195c23f9691087610f4b1586d71dc95a46327865708fe10f4b4c84812d215a6621d843d08fe195c3278ed31daa121c36b8ed6a5af10f422092d6aab33a34aac8481091210ec2438ed708fe193c32b85070dad5a5e7699695891a3b7aaacc5071d1a10ec21e847f0cae193caac8ed32d23123436b8edeaab33a3421d843d08fe195c3278493091e1b5c8374e8d887a10ec7f68ff9090a3ada6e4c43d08763a346e452918c16)) (q (ReplayFast.packedGroup 6 0xa8405d80d927f9497e37894d68fdf065c3f78422a44f42c43165211880247eea9081dea3ab100c70148718bea0434438498f804e095c029898f24c946ce0448083004146ae12e91f6a31719b4029826526be4ce2006c0a100820032890c5fb0c2e42a40ea9461230207ac050800ca22b1abc3cf86e902751ac637486b10cc944262f68626a20b184c93c51038c1658fc31250d58f6658f285cc69b04b6489a36dc67d0db5425602292ef22521a2c3d0400d801a42e2834c00d25ed3f4600691089d1b0034b334e4b801a58ea714c00d2bc137d600693ee82b300340ac4ded801a49da6f2c00d2a15374e00692109b930034a974ab3801a54d2534c00d23f528a6006925e943f00348d940d5801a035250ac00d2575282e0068e4a941300346f64a05801a37d2501c00d1bc927de00693ca8dfb003437e49f3801a46aa4f5c00d28bd279e006910293c70034a2a49d1801a514a4e0c00d220926e6006918a8b9700342e5413b801a04ea332c00d0cc90086006802093070a3c36e47d780a205fc07787d7130518fe335863f24cd26b602384fc909321249ab499d807e11624c1c02700a201fa4bfc0f1033200ec6e94963a242454a4a6c39d2afd251e1d2954c9263019c142924a925b1ab41429350924b124c60b4921850245423bbc6970eed24163a386de91ef00ec03288ef83320242475c6490f0919861f985f12a5a072a0cec3ab0339195e28685a70a8d193e08381c68c0b003416682cb014244522dbc2a11bf6105c1f68e2905ce01ac3788377059513c6006841705420c84172946903820facab680212c5e561a234c47724e911061f38356887f29845fe83ab182110f697795bd0f4110c600686891be90dde0068469049508de00491d4818f36543d88d54803f06d41bb81ac802b005475c825d1fa1005613b825f1d5d003611b800d0b16193a006c015087e13c42db8773018e10c4b5c8a290806003450a87b1003e10f42208a030bda58f409e938d2191005621f85b70ee6031c21896b91452100c0068a150f62005421e8925287258f4065813d24e916de21882370b6e007a278c431046e007c27885b78b56193a278c77309e228a40068a152d7226e450189ad0bda0fbc1ce951a89e310c400f843d0882058cb4e443191de251c2188a09087e08dc0068a150b26278a21fca29001a2854b5c88ef129a57ec473883d0f62171a218ca090cae19843c284f1001a285411b89e30b2610c221dc39b26e110c6b5c8a29001a28543d880150b8e2244858862d12b64c4409e80cb133a565c1898962846f141411b800d142a007c21d844113d616dc4904237801a2854b5c8a290f6223bc4a686291122237c8218773046e4b5cb5c800d142a28a4477894d0f6218a444888df208642c4063862d086215645044431ad7228a40068a150f6208dc4c19572846f5ae40068a15145223bc4a687b10c52224446f8957003e162c25f85b1097a031c50496b9001a285451487b12872100cb1e80570372410c34d89830f7a1e3c477894d087a10c421d8775028a15742ad88eb143e41c48448ee325821c343368029013e4f6a063c8ef128d006e2ae8ff8801b007c53485b5046e5ae4006843b0036280c4f1843f0c0a24b451487af143e4eec063897f13e6111405c8f0891df23bc0de85ff2abd23ce20c815b076e4b4a477c1bd11de2854b438a6891df187400f90c32c425a6cb5c8983001a10ec00d80c111de37243d88a05156627dc498956091df5a6c4928a0b2d7224b431483f31122224c46f87f5039624c427895fa846f08dc00f486590da2192302c7ab003e504c2fe85b52bce1e7211bc5b914d1007e4c1801f0c0a08dc50a46058c2a17ec00f87ab21aa24dc3cf401f803e2854b448a68803f007c49688f70b1618144f3812d28c9181647b861f2d42562c83486050c363a34b5c88f70b1610f448288f311de0fbc73a9061107d23de4c189d1145223dc1f783f1135a25fc18c83030626287c4ce896312030844aac48f7920223dc50185ed1c322274422801f125a06ec201842306060c3cac583a5133a25fc17289b891ef007c49684032d6e562c4d683ef26d6108a00fc98303865aec00f85c7112623dc3fa89d12d16429cac580ff271d268e8a78a770f79007e2c5801f001a4254ae2876f026123deb5d898311261fd4b5e88f7238a268c9c780ff25022702b5ec5f111261fd40e183f31262072ab45c5f11c32138cb4556bb92025aec0838a02ad775ae44f392bd214d5ae64c189d0a5534aa444956b7825a4e3ab55c3ef2d55418685888df0c5a4184afd56ab8756108ab51d43905b6301ab45c3f32d15572609487bcab17260c48089d1075626b22f0c26d0bc13a6675a8ebd11323a62ab9c7bd201d3d563d69572930757244c18a152d46562cae48f551306285450f8947145227cc20790af0bde381c4ce558bab92260c50a96a31452572450f958b2d561c3c4ce56abab16260c50a861d2d56450c206899cab173d5400a958aad671eb4b5956af88225abab5ac60922355ace2069572ad63104c876569f9faa407c16e8f4c9d1b285474696a10b3628a44a389e32862280aae4cf55001a5a7c38287b70f3657248c98351085d5abe1d992d2ad3b18642c4505d881e382a38ccecf04ae09c482e46c9a0123fe47a388991f9d099e36482670e313d56b4e95671ea9) (q (ReplayFast.packedGroup 6 0x40348af884d12f237142a98519034217024e6c6a500c225fc40c885324ca37044bc49c5a002094c4e2828d239e40342c28ff3182927167d2825317b526fe3c69461018924fe34b95db23da229c7ba915f127e49747d249af9eea25fc454499f831a061c7ba800d1f49266e1dd8788932b14b42f4435186a24c2a4c9c48f249d0e1e1608386931f00240028176930f03bc1b38181029d261601e93149303471443c935092f71004b55497587e620fc42090b10fea18b40c181c8846b017411a48f5882e23d24b8c5ab260106761f7819c8c9f17d4327496d837a46e24b4c0332a8125962448ed692a709e4b2f49498742394a4a1c7ad2d69250602991aa927f00ec4a949358b4e4412499c61b26ad24c64c291208caf17e432b44c3898624c244fc281113d24a633d94a2841f0ce4107491da9fe435a489c4172bb924460de94a6920f1864ad4423584c608d247ad5431b911f961158bfe8f4f592c8a2466394d23f4232fc1bb24a519661e194888ca3104470243698a1a16a4969433f8bde306a17ad6a50c4d0ad64ad82db28010ac618f919883ff3f4c4cf41fd8cf2263a00ec05d23ee407c8e99012803317dc27940138f7a5092005c019003a07fc00590f100261eac51288f5017f180cb49401383fe273405f801283c70e7418f833e817f002c4c283fb03f60c0c18c80bf132a106c4f78a21128217bcb0c954b228502fe187897b0e0a59aa005c00b0f4d004e00e8a10801707fc00e81f903fa556417a81f90016006405f89291e0637846ee81fb1e0a004c328830f05720ac415a89bf135e24744e98f111bd2182420487f321621f9489881ed06d2032c0f189348ca324444b8896d130217dca4387b10c1250fa17ac9c5061e25d20fed56f03fa07fc17a82f92caa261a17ac965060625b20fec1fd03f20b220ffc01903fe194449982f48ca31edcb4c41ff83fe2614209899b12d207fc4c284132b72197c32c872503f642bc183894083ff194417a841303fd19464b4801d0cbe19643288663120e264c49f829b141a102c3d58a16920f25a448983fb1286437c4a489411eaa241a86fc96912260fec4a1865f0cb21c94adc81fb215f034c4cfcf3f05b23d2a4a1c99f132a1eb44a1491392d256e432f865903f6437c392891313352896a12956e91eb1eac47a829a938f04a40b948f5944a23d44e34a258f661eb44e94a1b87ee37a200ec0190bf645dc00e93bb1c99250e50d8943144a42bc4cd401d803a0c6450d401d803a1ee44e6539586a60f2200ed1771cc617ec005801d139a4e14217888f273d48462d794a0a2ef141c3d3d56f0f4d44c639d82ec8f4f07f40fc913105921e9a898c1fd03f20b2417a4969837a25a250bd0af142d3d562f88f54a1b3067c0d48582a07f0fcc2fb81c8a0571e4ca0d4f8d8b1a58f2438c50b10e13c561da9130936b54d478889a985760ae478149a1856e45da4c1c3f321b229724b0c95b2a96500247eceed1f6a05fc7c648f58f6228823d3c8f5138e0c444b642f593421e9c20988fd077e0bd247ec9a1082623f417ac2f5133523f6b2887a71306196432893e709821b5a3d3c9a10f4e10544a147a79342104c3d3898105f2267a3d3c9a10f4e104c4cd47a78f4e268420889b513420fec4d481b91e291e9e0fd89a10c22238c1fd880103c21e9c3d58411136a52ec47e937f05eb25ec17a89608f4f0fec3d3870b1fa53c563c7831f272a25ea4c1c3bf2b4125de25a84bf0a9924de815825f207d07fe0fe81ff2cd624dc1f64969882a437a4a7c59b2d1924ce00581fd03f20064a8048f5861e0c644bb48f18ef64f221acc77b2a410a563078141242104ce1fb95a4802707fc0fc88f100261d7c1ac89a903f254bc47880132abe3c0c19a8f06802723c44a7952f12d226842088419082e56e409980132ca21304ad040138cb219440fd81f9052a07ec0058013003202440e988f4826756e4499865103f6002c009866300321dc409989830122047c47ac0bf1e0a23d477e49838cb219440fd81f9052b260c14a413383f607e414780190016007404696ad026524ceadc800b03fe07e400c8357284602fc7818f071dfa3bfc1998932934354bc0058019130a02fc6ef90de90670ccc8a9818f106526160dd90de92d3002c00c952f01863c52499c93301a6261247ad65505ae261a478c00b003254bc4a783b507720ef406190f1001600740988eff11e226844b4830f11e9268618789a092d30414187891c91e325a447881051221253eaa693c1129d557e0058019018555361858960aa6b0aec15b8fc2a78307ec0fe831305fe0c5c4b6896512ee104c9e0552f815a43c4494c929016625eaa90c31f2b5d10c620b82a105de06ec1f68327065210c405d80bd00414c063b79300a26308e4898551b816e02d4580550b85de281417454d7a1ea5ac2769ced71da55216177954301a9519600780050181517e20a93c292ab25540ef53dd86424f72a2ac5f7016a13caa29c5f7020e193c22287f90fee219c43693fd89b6174429353ef82821654b1e53db8e16450a9e5c5f329094e3e2ca86269ccf17f40ea8e6721514e3685b94ff14154d7e3039108a6af14540b28582a6a316547094e67aa8a003473352f78c161db296bc7b12d5547563d891d4a5a711bc37752bb8b1a142c3129277a4de14a2218c2a105d2437421882c881b3) (ReplayFast.packedGroup 6 0xa2c24ec0611f8900b604a8ebf096a00b2100c0951d7e371c251802d202d02560258095202e1a0402484b308b50256025802d08fe12747ea809520021a5c6e79023096240341008fc504e2232c4468191030e229c7f38fa522be01c41c08e152259080624e82011fa912760298265005a11fc02584b1093a40348008dcf24f6408a11acfa5001a3d32100c09503f6012c34782351fce28448008697005a11fc2a18fa504024034b3c85192679150e025800d0a6b03a47a6423584f64c92100c4b10059025624e802c80a3003478b402d8096012494590230cd61e34028802d1d7e447c7e2802726424474454809527a2406c180901f040246ec5ff420189162ffa04ad11f1f8a0144025928b20461e340168ebf004e4c8488e88a91022234419a85190a7a18fc249900c805b08d4025804900ce00b47e2868f266209f41138127012900b64ac900d046a01443c6804b2516408c3358e430a6a150c016911d11522234ad69000805b012c9459023066a4c84104802d1e2e1fec100453580964a2c8118051066a1e34335804927a2406c29a82b9041114d6025804927a2406c4ac900d2516408c3c6911d115222341808c14846b012c9958fd5009601443c68049201a08d424984871d7e4004034890f09da406c80f8301114e42f491b88ef1f4908d602886bd00964a2c7ea869920461e343358e4324ce08d44538fa5217a03c440d8ebf00ca066440b91492002150c29a8e6d09f23d3240dc39b182e01dc14b40518f1a012c94590230cd63f9c0288fc503f24cc440d85190a7a0a1c13d900d1d7e3f54249805326ba230c45388ad203e42f44408e6d01d63d3478b84ff001a267c7f985a280a33f9c02580611faa4cac45182811d7e009c486804b1c8640344928fa500a2061c075927f142d24960fd804901e239dc0cd8071070205dc010861b229213448db490d9146226c02582811d7e124c48648a391463afc3c68959124a40324acd32b00952436995900c9147012c44f889b80c23f523c6c04b04a21e347f3881b1f8a09c412c8ebf113e3f5240dc68f26491e36128804b009209e413782631d7e3f147ea89850d1e4cc409382268eef02647f3433784a209d4486404b809612d419b46e3a30a3f5219bc77712f1012e5068f4d13a63afc40d901709160cdc7ea805304ee3dd43bb8fc50dc6012c80d873111462562025cf75004a012c40d90171b96264480646e39036405c7ba83371faa19ac33490232036333c8068e850f261f6481388af11350cde40d901704ee3dd43bb8fc5066e406c33487310dc6407c349878d2002122c02a86c5114703ac4578f170fb24d84930900c8f1b28344e246e3866e406c40d90170eee3f145068f4d1eea14e413d8fe70dc609dc2458697114659da19bca0d1e9a08cc40d901704ee1ddc7e2872d066e1f64457911f08fe18ea19bc81b202e09dc3bb8fc500963dd419b911f1b96400423f900d00aa49823bbca0d1e9a206c80b8f75006209ac51287771152447470e88851e2e0abc022878c8eef3afc80b826b09de40043bb872d04651dde2458776944b405c1358c31223a22a4487901b0e622f6c512900097b7406c80b84ff17b530c61358e1d110a3c5c15791e0941b283407484b51d7d289633786970d8528365068fc51036405c7ba80311449305680f8bff89da4002512c26b01ce3c5c3fd8a252036400433a911d115213b45edc301203d289634b826b0cde1fec80d873128f219d2506c0e91d7e12d488f49a981d23afa40dd3291e2e398440d4979a23e3f12486d1511fcd206e0758ebe8f8303bc088425383323dd2100c2b9203501863e08ebf00c240041008ff51b8e405c34c866f04a613b480f872d141a598c7a646e389fe4002100c201141a3d32100c03500c240043e08ebf00d2094c100822b05ae01644bc8f17007212a4276901f0d3e47dc40c881b223a230433a898d20360abc18886e3202e2434618900c8dc719f43a186e30e1125e602c80612002094c4d4930e8f8325e47fa802700c240043e089c49443230c352497980a60184800825312f2405c34c8a2123ee39b480f84ff1e9928860138819217a44744f78e1d0cea11fc50bcf170ff6406a506c06113a713bc80049c589de3d323e0c2d700c2400412989c50cea406c4e987c1202d274e12986990922376c85e89ee8f8301843e09000938b014c4d4c80b217a47dc352497980c240042778f4d2652039c78b46a589da407a030c9d30416018475f84851fea4ca45084061841611fc4e986a500c2094c4bc8ff5006a120480691cf1fce26a440c911d0cea2634990901b055e408c3a18db5264526a68fb8791203e13d47a649799cc2274a119c4f5203d082e4e986a500c2094c1008a0d1d7e13044bc8ff5121e4ca480d82d11e2e26a4105880b217a47dc119901f060e1cfc635497993a6283475f84c108c2094c4e289791fce0a340cf8096941b2834508c0eb1e2d283601389d304a64ca47fa867b2546202c074915b1e9a0abc4df49d3a02e274c80b86a504a60804115847f0916120c2438ebf1fea4034506803f121a3874031880b1e9a42f43c84a0da02e08041158f1713a611fc2458483090e3afc7fa900d00722434a3293410c0214f485449ef804e19bc40588a722b60c4436249d38cde094c8d449cd9cda3d324bcc9cd1eea231c97a880b1026)))) (q (q (ReplayFast.packedGroup 6 0x12e014901700963afc13b804b1d7e06440168ff500963afc014962d202d0806b169000812b1b1c80080538052405c34986a48097012c04a8c1680970254014901700a6400434b804b1faa00b47fa827d05023f147f382012bb644944d742019f4a017c0149017005a452c7fa40958052405c04a81fb84d63f1204ac25100a6012c7ea80670052405c016803d04ea0cdc7f3900d01324bf444f8ff30a9a3dcc2c28d7480a7012c7ea80670052405c0298095030b09ac19b803d1f8902560258fd5012a58a47e2409580a6012c7ea8067030a492c7ba895121ea23842b980951e2e00e44908fe726122fe20c2c04b1faa09f47e282811fce014c0338029202e00b47fa84ed203e490492b89631ee902560148185202d014e0258fd50052405c04a827d1f8a014c78b81859d061a92029d00d005a3fd404a825100963f5413e8fc505023f9c97a8f750d72527c470806700a60664a584053805a3fd4806827d1f8a0a047f3936d2046094401a80530aa6019c0fd8fa52876160c0c485150a2600840508185115222b488e888123d2169480d861f1406278c66f41858052405c0168ff524ae18ec80f87311406406a04ad00d00a6012c8148fd480a700a480b802d1fea00e401d803d1e2e3dd47e2851f13410146193940c809700a480b825f0096400402891ff1e9901460149017005a3fd4336804b20023894119404b80a2012c7a64051805a3fd401490170cda0164510404b80d2012c7e2803d0052405c34c802d1fea19b427f901f1186495c16c805d1152229c7d290f7217a08c41b084ad201a39fc12980908097082c8008029202e096402588a7217a08ac27684ef1e9a016411a404b8052405c01692a11fe900a60258fd5093a0254353901f00523afc0299303200200f402884c128e61b7c7a6874324461cac80d4095812a00a42608ebe812b014c98d405180a600a475f802d1fea11fc028900d0902400404a96411f89014e0148ebf0096150c7ea405180963f540288fe7012a3f1423f825b009600a475f803d28e61a0c9b2969f1faa3f9c8f18fa506c60e541768be680a300a48e78ebe8053012c7ea802d1fea01447f38029090a123c800900d00c23f1434184aa8053012c7ea825d00a23f9c0168ff500963f5401482611eea09a47e28289030a014c4248673040109a6029867b04ae2122130c0511fce012c7ea93270939080639b901a830b012c7ea825d203e00a40288fe700963f5402980951f8a4c9c7ba92610fa642f44a0402980963f5424e81851f4a01447f3804b1faa014c0168ff500524c9c1448f7502fe097403f87d521ee19dc8119513142106160288fe700963f540c280951f8a1a0c1448941203e07e639f9162830b40348ec9001009647cc7ea405180963f54029802d1fea00a413081f900a2207c3ec8857189201fc80681851f4a476413441f9805a08047fa405180a240040258fd504c2014c0fc84ed046907e64e98051812a3f140fc804b1faa0984029802d1fea00a44448e7b241e3e94169836104fe21643ed805100fe3dd40be804701e214d450f92f284ff012c3714269a30a400211acfd5203e5a7c98e40959136012e0168ff500960a1475f8095040312140c8c1912001025604a8f75009609fc7e282851d7e0a0c7f381fb01d63c5c11a87d5223a080211ac0e90e2608d2100c02d1fea012c13f8fc5050a3afc0758f1704a2263415789bf0a69064607489c4812b00b47fa804b050a3afc1418fe704fe3f14128819110261f640748f4d13a601462429676809708047e2809500a23afc0168ff500963dd401980e904d23d342779001090a015493f85e113ba406c7f390230e863742100c0511d7e390c07580e91e2e3d34021806d09f9064613688c6812b014475f804b1eea062c0bf8fe7227a3e92028c0511e2e02540738f4c812b014478b802d1fea390c97d8fc50cf61ab40258f750a72407c26086db2036135c44588b9109a477c4b4902280a3019c26089668097012c356802d1fea390c2358ebf0052014423f84bd094e40348008ff300aa44f40388fe7135a09cc0c88fc5132601fc81187d50cfe447410086d880a311ac75f804b0aa61ab40168ff51c862384800848500a240348ef902309863e9404a8fc5135a01b429a4095805a3fd401485a31fce4c6404a90f30401168e389826d1019130e2358ebf005a3fd4025855311c24004242913d1fce09cc60b405188d63afc025855311c207ec7f980e91e9a03ac028446b8096154c26184c1251240349048ff28097012c9938fc508d63afc260889e88d700b47fa913d1f4a0254425884f11021f2c10093191ba24034811848f030e14742d14201805a3fd43a1901b04d25a4204ac02d1fea19ec100809520361c9c39f901f0dca09a415c896b2d2102560168ff526320252100c02d1fea1d0c37c80959ba2403473c9022809702547a6804b1351025604a804b1d7e3f9c356802d1fea390c0368539135a407c1398fc509de1b6c800901b090a015434e969122c211aa04ac095094e400204ac04b1d7e015423f8fe7005a3fd425e900d08ce214c42c90f70fb639e46239023268a3f12025c4c1007640b2016c0951d7e00b480b804b24363f52025c201009600b480b8837201a025475f84bb0c7e48247f985851f4a01847e293271fce096c3f2463f805a405c04a8ebf0a87) (q (ReplayFast.packedGroup 6 0x23be41c894b28be223241cc8ef107123ee2c785269073212c306878f111a1f6428c8503086610e421b93f70de2592c47d858f13ae38bc41c48fb911a500c3af93f70de218343ec8433087210d421b852510d221bc43988ed10ce15840dc84d9027a551449c48ef8fb217cc4f8484b9096281a476c439086e1e3c30688228fb31f64513489f887210d444f48af8c2a232a3ecc88d0fb228042fc85b50f724e7a3ecc88d1096140c4f08a0711fe22bc3ec945f1289226e2f9886589b62194293484b93e2212c44688ef0b5e169c2c5843311da23ec44d885b10c6244449181d5015a137437893f6922310cc21b80b50bee136a476c8ef0b1610cc21c85f311da21bc29380ff270a244449548ed909623bc2d7858b086610dc42e88671136136c05680b503aa23b2488c5f5111a23bc2c5843308721f563ea8524921b11e404848ef911a234630988ca911b22344e748cb8bf61ee431c480d887210d440647ef80f61fba030c61300c123162ac8e36918709fc94748b988b6195a457ca070b2e23fa3e2d44702ba14343e248a38bf6228a456cfed133a3ada451c7b50c71227e3959342913710cc21a95f0911b141c18c8a1c902b0d8440a488b8f120072444c45908ae0014a66488788ae592c3458798907720ec293485780d20242427c11302b1212e28189e090934f7c854481b8bfa075400590a8902f114ca2c48158f121dec00e480d8e5621d42b047e9815a43e23f2c6f12cdd1f7e0dc8439086e174c40481de8fb3183c3ec887b101241723ecc439086a05042b047d58ebe500a3e9c61b27550a6610a86d105311eee3dd89368f9b554c3b7934e8f830c849e9835d076a4d523c6c2a1064e0b2c86e804300411dde443843e856b42c446f82b48ecb198c398c87914351cae21b84390f991c6620b94168e27180c69d46fd8ece0984238802c8df33f647ef84831fb51bae37583a1074a33ea375ca8b073a2a72371cd790b32365a36dcfdd06ce3e72363c5fb0f411ac635483852b451a963a190ea8d4718243058bc08d1f18a4332c6090c162f4a331c5ef03b918fe382812928490db682c836d1f6904c60108131026e02ecaec463b87c24382302c6050c7628dc0868aa08c7704140848b328c0b2c44542810719fd0e4e37486ea870f00e4031918f04ae52c2117c2d700b208ba106c2a1082e0e1c50480f30725003619c87650419002e005800c8bc3002c8d945cb80161ac22d2c00b222910c600584308b47002c9c645438016399a278c00b09e114e600586048a6b002c331451d80163a3226bc00b22c9130e0058e4a8983002c71444ad801637d20acc00b02b112ae0058dec8953002c6f2449d8016374a238c00b156511ae0058a6888ab002c488438b801628a21a1c00b143d035600580d4866f002c50542e380161bf2161c00b13e509fe00589ea84ef002c4f3426b8016278a134c00b13a1098600589c084af002c4fb42538016172a09dc00b0275093600586648043002c010423580ba1a8a119c38b0f3908c629080310f81082e29885c0840340bc100905b04ae3bba100c27104b23b320c8c13d12a9061674b82bd1ded043e38c8ecf206209948244095827a536a030c50d0b4e160a029c2152361013e73280470a99012e8db8455122900b611d95ca805303bc02b87be803b00740149017005a3fd402584911d7e120c8008069091a403423f8184803b00a480b802d1fea012c241900109da407c029866d0e5a22c40149017005a3fd402584911d7e120c800804f1f8a13b4246900d08fe01842b98fa5003a58a47ea40618052405c0168ff50096120c800847f11c23f5427789cc809f01847f3804b005a3fd4014901709064004246900d09223afc21981f1006a02540d081a51f4a3dd407791530666202c40887df021e070c2778f4d009e015c78b87bf0072026c0604095809611fc0168ff50052405c241900109223afc03494b11e2e013e0149017005a3fd40258483009e4002030c029202e00b47fa804b09223afc241900100d21234806847f035252c478b804f81ce2712025c0611d7e06440168ff50052405c336804b0fa61f648af88af12de0252025c0611d7e06440258029202e00b47fa8201094a13bc2378471201a3d34027918726723dd40be818723ba3e92100c02d1fea018475f81910052080480b41fbac1e07aa030c191009600a480b802d1fea07ec7ea80611f8a12fc254900d2002082c4468e890eee408a105c04b095240040fd92a51fa907ee0258029202e07ec34b820a83f70644025802d1fea00a480b81fb04621cc439a901b204e12fc80690ef0f26408a118c1fb032200b47fa8029202e19b4362802d1fea00a480b866d115243dc2278519114e457c0c8804b097e12a4806900121de39fc92e90231eea3e940cc897f01e220547e241fb8322012c0149017005a3fd401a8fc504fa12fc254900d127e40020c8c1fb03223afa0fdc02904ee405a0c8c029202e07ec0c8901b04623f541288029202e390c3f48689007a4dbc78b8227058609d47f3834306f6039c96f82e31e9908c6014825f202d06461288029202e00b47fa827704be09ac13a8ebf1faa3f147f381911e2e039c4628f4d0a72407a0c8c0992046019c0258e43049a407c0c8820b895240020c8c029202e1a4c025802d1fea12fca7c900d02fa067c28e92dd1f49) (ReplayFast.packedGroup 6 0x346a322c66101ce5862321cb812d662f0a320d31119b518f631e8c3b06162fba31ec2f905fe2f7a005d423001643c2310c2e30f19174e05d884e8b47180cb1842d59002200c3e3882f05a9153e05681ce8a5716fc80744bb8836440223ac4150c3a59cc85b404f84424dec027439186420ed41c844398f724e2221bd64f1cad00662fb840f00323884b0a44338ee604f4b5743db87aa093208dc4572c961a2c3cd40a9944e20e4304811b015217c421c843728ba524a08dc0a9107217c421b8439144e18240db878f104621a423a87fd09760f6c4f887ab086639f44be96312d2e17fc3af8a012b0214944d5924302350f6e51383db107113862ff82530f3112ee41c89cf0f62289a23ac0a9107217c40db8439086e1e3c30485d2887b1434941443587e60524307895487ab144c3ae40a98faa02a450941ef8c3609fc0f740a992560f54054811b07aa02a423a80a909760f540548a27087a127c2198435284643c4a30811309c2511c050802100de3faa270c6090f1e25140dc872b0a56224c3d5868e887b0f540548a270c06162c219843521e2508423784e10f56153c4a2916b0a2610f47f5454f8c121e3c0dc840f0fbe1cac09e88e3291616122a2c6a909b61b62295d0f1284a4bbc3788e630ebe02b4a1180ff086610e421b8e331fee188441192eb10d227a421984390bda14aa270d425086610d487892ef1fd5127e24f91270c7a073a26dc67f0cfa59ba26cc4790ddd02a61ea84d9144e074c47f859f13c2162ca1180a9128a50c4a118433086a1eac3d68e63284a28743b3854504d611cc7f544d9940e16542d1411b823623fa23aca070b1a28021ecc0a1035a498c01c80208237166c50040a98c36143408d812b07ae02a413f802108ea1f4a1ebc61b0a1a18040dd81e921f2496413f43d587ae281c513883912560f542c383d912890f6e3d68a1c87b327c40dc86030c121e3c2198439086e17bc26d88230f562184a1286f10fd213821eac3d5144e20e449583d907b6273a24fc04925164f44b3743db88061ec407f86090f1e1f542198439086a10dc1ed85ef0c462244449882310c61364378966f1b9e39bc735853f23d50f6e47c83db0b8e27a444e853d108a5aac4d243d9a84624aa1eac92b28460f544e783d7140e289c3c788390c1203fc49581211cba28044a281b9093d0f5651388390f62182449583d70a9e508c3d886090f1e03fc08f812107b6269c25d83d907aa24f41ce945113610f6e219843907b5153e21984392846074c07f83db13f114f628686010a7a1dbcaa9812d25361fec2a7463da5de59ba2dec1cf0c065494b3745a383a623fa2c3c61b1bb210548789423001607aa29ec6030a1a1dbc09685a90a95136e21c84370372182c96044b98a2a059408c903487af24ac41c83d709b6508c3038433087210d407f811d0242044c25d84a313d2149c43488730ac204f42198439086e12a449c81b90971136e1eb942301fe048487880ad10ea280225dc7d5097627f42f989ec897717b42f789e8897338cc41144af883603540f3449f886610e421b85ed10750f6e2f6886e87af0f5c47f43d9887210dc0dc92c087af12bc0a083db1212050c48d8419297d0f5621c84370c4e0f6444883d707aa208a1edc4af0282127c5008945028604f44db929328460cdc03784b887b310e421b82f507b20f6c96044b9886610d47f5853d1ff112be41c8607087210d42b0887b0fe212bc49584b90f5612ec4a294c90736531a25dc4b9093e20e449587ab0866508c25d8e63138619742a28fec897710d421c86070ac221ec3f8942301fe10840c944b9907210d421c86070ac21f3c44a85c6895f10d421c86070ac221ec4049555144d074613081d0894310542d1449f8faa127c49384a10a32128e3019095039e01246e791290d0e59ba250c5190aa61f5421985bf1fd9127e3ec84db109617b4306878f0a32154c32284330872190431e8643086a10dc476889f101a21a42938525021205fc96087ad0f461d8446788cd116e22a437a84af0b0e11fc36084b9093e128c2508ee4897312e476e84b71dbd12e625c84bb20f9161e3ea84350b7a161c83f8edd007e4f422c3c5871dd23b9c900800527a1161e03494cd0b0d12be3ea8433086a12bc2de907520da3b540349200895f10cc320863d086a11fc360890320da3b54257907292071f542df484b8a32154c3ea8433086a38e471a884b1c5d136e26d87d8911b10540fd44db8bda18342198437111a02b426d886324192236488888d1206247a488c5ed0c1a1e3c2198439086a10dc3d884030c4a4b04448889307aa21cc43582f50ac2060429349038bda183421984390c4a224c43588ef8a4e03fc0e7489b8f62108a446c5ed0c1a18942f68433087210d4448889310e621ac2af85270a4a1dec07f81090ebe073c48d9067123121be293926f0c451f663ec892e9097127c2de48398faa284a3ecc4330872180c3ec86070bda2124437886b10ce224c31387ab284a1bc44fa8433086e4b3c27047d994321f5642587d510721f6449785fd03aa42a405680ff13ea21d62198439086e226a425c8390fb2140c425858f13c91f56425883911de183c48887d510ea05044814875911a20e447789110c1e1f540a4940713751f563ec85f5111a10cc21c84350ac221d443587d492231f64281858f13c1))) (q (ReplayFast.packedGroup 6 0x1d84958464390de21d431244ab8ec61d8407e84ab2712240c32145df8c161f4497b44ab8ec203f49c480fd0bbe1d8c3b0890301fa1d74a6e84aa8ec303f43dc8da50ec61eac3b08b4d1906510443ac6091b551d8607e87b91b4a03f448c876127f21eac3b181ed10f51d8607e876126ea1eac43a80fd12321d8c0f6889e8ec3246407e87b703da1d8248cc0fd0f721d8c6d287b7123e4b1448c491f8f6e1eac48c93750ebb1d745a649198f122d342f8801d1236336cb598daa913f1edc497889e90f72d342f8960710f618a243acdab10ea224c3fa8abd238a343a43dc86f1b11190eb03892f0c8618a444890b125ee336a3aec5f11b561d7455d96b314f121be44987f51436343a402c441275e0d7a3b1c0fd0c0621bc07e876310f6201247fd423119710bc30a81a711952016753880490f703f43b192c510f603f43db86030ec643e486488ff0826508c30181bb1c9a028c1f689159bc64da4b37865b8c9a196a43dc0fd0ec64b1407e876328c2508c089860321f202ec01081d309461edc3dc81bb11fe104ca05918905420fb45049509034e378cb3787370716412c03a84c50a111d8e30180fd0ec621beb18956710f51d8e4378763123e03f2488d5e3079521be07e87632b3220169c488fe8ec71d8c48c886f01fa1ee4402815108261eac3b1860321f239340518910900b24543b1c0fd0ec6201448fc42d085e104491283ca900b1d8c07e9461284621bc0dd84ab08264624150876112260fb4079838a8ec703f430190f910de05443b0879f27120b1c4028615085e489473181512846232c32e92030b8212f425f944d0ec523fe3c4891f00392016402829a8ec31eac3dc8761100a104c15088fe926300440028136924b1c2cafe49119b4a23feb0388ff112242c45e29113157e453469c4805ac0e190c40290b11122240c47f4805a5ee201453c49039b4e1eb46d54643976a17bc32148ff90ea18a42f78d8a90df180c07e8861882a2036854946108a91e66b0d8da488ab187498f84548db708e41de95b681fb03f428386da8e731e4c2a646fd8e42147236dc9371b4d1b0620d893081fb03f46d246618f92207a320ce632cde1ce4389463f8f564e7207ec63f01f913f627e82ec8c7f358c3d88daa83f7586c29540fd9ac607ec3608d630db636ac330864112721c7c38290dd017659bcaac868d00860a840a986090c52224485888df178a444c316896107c204f431f930b005a08f4010853502261d4c07e463faab218fc28296288c8319042f78303198d19062e986090c522244858864117891b6e36d81fb1ac51b6e6b186c10db619863828799298643740568b4d0cc22f1236dc6c10e0a59bc6b18861284643c4a30913901761e64aac871f13be4c2c34695b30dfa05d49ca87892c3600747ee86db101a2a42430d4c312211efe06287a590de3c620adc321076e25b4a24815b0832316c6f947a3817a0082360cda5124a1b043d18d61169617c46d486090c52224c3fa94871b0d1e8e18c8d4f289e24943608b290be218a444987f51122237ca208c610f4635943b28de919ee0f443d287bd232e4b2c68d46c1920623fc0dd86c102a624dc6b08da91786361c3df86631122237c71b886105ca246a430cd870cc622744228bc31ac234341f78861084608fc1ce8d34927317bc6c449378632358a321c643178d174ea11811d0ba643c2492c9251ac5000e8e880028d831b0448146d9a272403a360c6c11abe0c646d146c191fe218436083191b5224946c385ef0cc6255c448870b11be56cc48d90428d83218447f8a991ac23594a2787ad0db22ca40f685f1174a18a436088908db335846b287ad153223fc15081bb0c06353c33188910db22e9420d87bd284a08cc38380e12a1524be2f885ef167124ae03c83ad0329249e38386ff049905a61da8211064205a483549258f661ec46d444e389c6198a491c5ef2d6505a6220816929aa0a8c08c8020924346f47b24909882e4fa2481c9091205247e66d8307123736a49cb8d3490c3218460583171ac1246648c8bdf0622308248cc3170616320248ac91519b20c4461d4915860e0be464045dfa1ce12be66d82ff184512ae2558bef062e3362255c30705fe30820fdc30f1905054e20d82a10712054c25780d50956177c85b415382a6044c0fd49118f32358a484c30f06223582481cc610632320247fc8ff19660c6466c48ff86060c1c6b048f987ee072a476c879290d233e01f81b4919b17f41c482572152003c42748b785421d043a293350596192411348a5a7e217a2450c7c90c8d227e5a58adb1c0e2d3a43dccdb05f2320a43ac6631b1121be43780b7016a2bea437cc7101662ce2430c31906263082425c40307fa34e23dfc40308022f1a054c7bf101500a60548028907702a445240038152000a3dfc0a90f7d191e0548646907302a445047c981521f223e1c0a90f8520361d28d369013104c1509229231120163b6914d19491ff605a859d28a51fc614680968fd3256c40280ec8fbf3fdc3ecc6371fd91c0e150841b037a1c0c98b951f058651a4a4247d589a2543a3d1cd6519665acc6b047998606336a3b0cd330f1255a400e475d8c1218a444987f50ec25acc3ae47619a1a47145a5475d9612471464d472b85b603b237ac3a525e11b6685891132976105c68d46c1a162237ca5d89610472) (q (ReplayFast.packedGroup 6 0x1f6c0a5807f01de3a8228dcf8b207a1f5c77144d39f6a3ec47d6916d1d55087e10f82ca889f59b422785990d4618a4448889321621fd42698e5b17662e8ca438ad889a72f043168d5c889f113c5d892911a51113e30486291122396c56a8b8d0eca2eb2226cd4b0606330a017c99f08de11fc0c881350c3e154c4fa87bd13e63ddc8018361139a21548e884bf1d82015461b8fa70c3e267c4fa87bd03220abc23f81351eee11bc80189cd10a619dc812885510be43dc4f994510aa615d400e86a1005e12f480c402fa89a59b430f89f306c21ef409a8f77005e4074493874b0efd00be3348e451c92162c23f868f112612c43fa8ff70066113c017844d0a36134c9608609285a182cb0a8ae0939b154c23284670d42017c4e64677a1ee447433b820f1fee4cf47e349f58322187c4fa94512cda1ef480789452c1a1e8cb0f49f58c3e27ce1e486eb294927c69a9803f0df11b561e186d483af0084271811d03ad27b606589e693d70f243758fdc93d30b3416880471371279e30596048fa3160428485150fa127962d8899e93c705840ab89be93831bfc99b966e8dd727043758d1e93c351441e449df860633524eecba90c1618a444890b125ee32e24ebc31913a70c0c67249d19972171c44890b125ee2ea24e0c6eb1381273e0b781670041273600e85751f4d2716a56900e938703a475849c1952a0eac67849bf89c643c24ddc32d0caa48724dbc40311222274aa88845113526be4d791069363175c9834959827a25624d7d3c7239126b628686ee935719243549129098920863c18781104126a620192d6934f560c97384c4934b01bc2c24991817626424d0c3430a2a13e437743838bae14541c1499f8c3e14224c9c3a5075633ca44fc403113d264605e827e930b0a84a60497f924e59ba4bec4f90b1125e605e821305a125aeafe86ee92d30c4c5b2494d87de2532427c161109d1e8e30c86090c3e590cb0c862911221c2c0658e5b0bc6337a2ecd61308de2502271c0bb0f450836383877083c71c1486e41918376078c27185d9041a064473984ab128a50e40698951959233a4a1982e51a892516564859b1b4106460c889398bde36520c8c4010c1606443f7c627113a211456496ab1a310646200858b0fde18048ca8e41215204c4200860b1592346430c847907de0eac0c893aa8fdf24e4564420d89c6074c2559421041912ae2f684aa841b078c2ec84e30fde1004b1e813d2872034c065860b071206ec68c8ce907de0c6417a8db307360e74a1190f12ab21c7c176820d1a891fbe0e98da10b3235fc18c85051b6517666b784e383c6251427187ef1ce6252ca7e8e73081e182c30f89512872189c7018c072c7a032c44887730e1604f493a91eb0bb125460ec858b12a11fbe20789690bd617b42f790f9215202ec07f8d830a1a50c4130847912c6162c5578d051ae60eac1f787ee92d3103c30c89690a1a18048ca8e41215204c423c89630b16380c04a963c92d31864207860b0c3e12e449786271c0658f44488773027a396c49fd1eb0b1124be30c81d90b16396c49f44e3928a078c207861f125e39cca7e960d195e380c603963d0fc21dcc385813d019649d48f5847908de138c04895c8925f24bc2f78d54925f103c30f892f0a1a18048ca8e41215204c4a18861908f2258c2c58e032c7a1dcc09e945a92c7186437791cd0afd24be207861f2c1a12e44978e03180e58f43f088910ee61c2c09e80cb0c3249d48f58e5a928b074c4a2894b8bda17bc6c1494583c6252c1c4840f284643c408980bb0042058423c89410b1650e47018945180d2566385927492a324fc2ecc6190c16396c83085d70a2a11e42ec494b8712074c2078caf284643c408980bb0042058423c89410b16380c60387e1128b1dcc38580cb24e9250630c81d90dde178c82a893f91221a3a271c40f201e584c23786ef27b657f225cc5d70a2a43e485480bd026d0f5e03495b083c70f5c5e983d703c62ea427184b8927b0c0c5c344e386320c4c1818bcf16ca24045c344b99752100c5dc84e314aa5aac5c843d787ae12e249ccd191b425aac2cd936a8973078c25c94510c3606ec30f86032b7e14540b281e909f21624ace89379cc659bc38287bc87af4654720834307ad24be30486630c4e35342cd8a9683c70e240f1815906322ea248fc5ed0bde2eca48cc5b1290112ae2f78d8483c70e242558ba9179e2f4c5dc84030bde07748a188930e1620a41818b870542180ca1190f128421c143d080ff022628245c8875f082e078c5cd489f8c1218a444e884507de226c181839d195121ee0b093b290eb4fcc1c5904a90df4ffc9fc918908260e2415081bb284643c41f681130336069c9f680bb004211e42c2484f82ae00823eac157022606ba371c5b10dc51f462f084c48ebb26e41f646e380421784a0a4643a67e224a2ecc021017643e21ebce4107ad12e625c94fd09520d0c0b5827f13721f52255c38902b351141f0944702ba035c0ac884f28190736a2283e102ba471c25440998ec203f425587052d2e02640e690dd2322544caac41cd895e02663ae80fd095658c42ff85d90baa175c3b096970e0a1d8c497861f2b3210b41f1841305960b34108821323ca51940608017039a05ec5a68099078a3624321858b0362023437140998ec203f421785bf0f3202649b1475d81fa) (ReplayFast.packedGroup 6 0x375c28048ad84220ed4a4c8e0d24751b5623c86d48cdf5114a2383e118a20d5a104c32f055e09441088fc7041226343378ff7096e4062333c129012e1c1410894990072464a103c32f055e09441088fbf125208241038fed0cce008c89447a788ae1a2c3d346d58126590401c92068c8b00043228a770c8a000430f8a9a8cb30c64181831317e5191645680010daa24bc32c85f10c8a55640f18705042202b44c582e511825844279492f8daa19642f8864511b30c645e748c188060ff45ce48ad8daa19642f88645127921f65db8b7f2d662eea36ac87d298621f432c800107e60c4c18185f119aa33346f488790c52171c304859b0b322a0466186d517ed21f60f689d68faf1aac2c247a39b0a041c558477f90fa2d2232cc6590a0a1964237847f0c3e06443eb877f112242c4000832f055e154c3de8e472006056c172805b10a6216488e87db0f46271480784b1097e12f47fb8ec1203224a47e3821112d20f3431687d392a63fa23d1d66d0b162d643d18ade8cb306443eb877f112242c4000899f02b60c4c4808aec82b71f4c586931115bd052e2d8846f037a05748b5814b0bae0c84707815b0cb226823ebc19103da1f5a43ecb4522362c1a3e9cae125ee2c3a3e8cadd25ee2c2a3bfc1912cda0644314860916b11be659a8599168d1a862f886448d0717c42f68b268a6b120c801444d9a321dfc6d0443d8c12523a1c6d33105a108362eb85130f3a08343cf42418d061b5a000c0010a0a0e3400081910e0a17fc3d0876b0ece11ac29a87d303221864000838d0bfe1c143d0876b0ece11ac29a8477273a113445685c711261fd443e86a10e8e2244120843d0fa217c45694241a16214342d5853b0df21e0c2c486bb027a0904aaa8097005e2e7a37cc3c90dd61be45cf82b5195922b622686a1071a143400086190322162c5d487050bfe1e843b587670a6a11dc9d5857f12c6227c09e878311574a44690444d871a00040c887050bfe1e843b587670a6a11ac22687d38542556486e9575008608f4227d18f05d91136000838d0bfe4e7430f86a1089a186438287a10ed61d9c235853508ee1d1c2e3889121621a4428685190e4e113c2d585510a761f4c3c185890d7604f4120862d16bd1f4e1e486eb1fbe3d947ec83130df24942227d009200e4014372831306061a4c3e98714889b0e3428680010e0a17fc3d0876b0ece14d423b858b0c3215fc46c878308d6064444f844f2ab2437422682ec913f17c42f78b3e8fa7230445583008d430e3400086a1071a06f400094c30a1a18642c587050bfe1e842f4876b0ece134429a846b08ee15fc3e9824f0d521e0c13f815d07921bac7ef89f11fb63f847f18fc90cd23892350c1bd0a1a186438285ff0bd213a435085ab02ba5892350ce0f0c3227ac35081e8889f113c44f8883860633a242acd55016a2cba227c30319410e36000850507191136021918e871b064442a80010e0a59b430c838d089a584c2e38891112642c43fa887d089e22b44418ad326222c0a456cb8b2622324a3e8c727055e403c80387470e82401480486930cd21b9437b88b3117a4ae438a8f47250a0b6427794f50ee652cc7e7444d871a064400087050c3211343e8844f85421c7caac90dd0086463c06082ed05de005c2689629082e04e428093630ae643d413d81aa889b0e340c8885500021c1430c858b089a1c7caac90dd0086463c06082ed002e1344b1481390a02113c0d6438d8c3e064400085c5071a583400087050c3e064442a85c5071a587cb368945125e175c3d085130ee2145434788910c161134b0c871f2ab2437406594650086418417688f5012211dc90e83c905310e361c6900e90ab000428281912cda2154b0985c711261fd467d8b2f1107286c97f810d1a9921f66ab8cfd14362cc242ac0012986064422687d18b8e224c3fa89df0fa2171c44987f52b021f5e1818b0c8fa32c54a438303192d1dfeac08b58889b59b43bf844d0c1218a444987f5060632f45868a1b19291dfe2cc89de8e972eac2ef8cba889f04f40b18579089d1a860de86190ad61344274827f216e0f8c4b982cc871b04d47b586050e8e40141c68ff908f213bc7a3936301ce52c4786438d8906122c45640018aa6000428c850d259a0e340be85ab133e11fc23792d302c6403c801887d00b519de01f91e6899f274c6b6438d8a1a187c4f9899f0b5211bc801847f06c2472c9698385071a3fa47eb825b110511962ff84cf09a2094c13b854a80b7119c8c2846500b63f5c34e8f4f258e40822bac4f70acd146e2898926805f00bc28d84832415146e7fd84911d6900be7f58fef09163aca000c02f13ca0002269c1bf2a4501fe01f804903590006017817d0322154cb36899f08fe11bc966807f06c2058c9698515201e400c7d3805f0002119c4a0885523a249247bb81390082022478c8ec12cca0394b0c40018002017c8b3407fa59a267c237802f0322154c28d92d30a2a403c801807f078e134a0a5d2d30a2617942eb846f0b0a11fc0ec904d21d21e1cafe86a91342035c044814a8a3711bcb368553027a055c0ae900f200601fc1e38fe92c224a446a287a31a3d01fe23f817d04a20234760805508ce21643ed807f24c2008c09c8f7689a706cc0d780890271052e752802302fa18642a987d1267a012408784d30a36119c42a885923a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x531423687d285af4e4416b89e302ae16c431580410272213c2ff84d123410b5e237861923ae022ca11910b234e01c428685a916a20a5c2bf86cf0966568ca48422f85ae0d8c18d822e9357084ca694977800201549f3899e928b2f4c2ef8ce8924b144c3c348058a1a152426b80908eff57e447345dd970e50cc65540ab854602aa078c5ff0a1a51642a380f10f2627a22a4c03f0076152226bc06500d24eaa236c9452c3e258c492947a858311bc2c292d323fa57f2141c5df252232a2120c2111009059e14188f90d3901460b3805082b70a5c120828e80ab00043db8054817b022c73b90a880ab015405e85a9133d02f602a8001078a187c2e2850500aa1eac2c585c711261fd444888df216200041e2861f0b8a12f425284bf084a0efc1dc8619017a032c27a84e905824bcc4bb91e5060a1dfc3b9846d0bba56040ad446dacda171c44987f5112242c423684d712b64a145bd44d7962e341c05a84d688db11b464c477f8b12144ca4186a328ea44d414986bb0efd25deae895be8eff0854ae742c18c321eac2c585c711261fd444888df084a0efc0de81eb0ad617ac2c382c10bba560434ecb0d16aa5acc22645dd9b3e1dfc4e644d7962e193c54642c19a2e1134127d6b3194102f600083c50c3e01542e28619097a129425f8425077e0ee46ec9391017a5194045824f24ea16242f286a30582119e14995c7221d093ea32919f23fa0a4ca868cde817b4e4430c81bb097202f412782c107da119ca7b93f488cf06ec273965c850732843ff8b90849f1864149824f29ee42a449891a7233e1622127d1fd2b8e55e42c4405580021edc02a41df850e464a02ac24f0002187c02a83c50a1214341dc861925a6077c4e984e9037a17fc2f441df877e0ee41e28dd923ae46f40459391050e25dc3c991928117475ca3289c480ab000421283bf07720f144cf81df00aa13bc97989d301c616142eb85dd0bc617943518deb054a45d44d584d70da60854149405583be267c1278001084a11fc1df83c504a2154c23784f50d62084c04589dd20123fe475b8fbf00aa1a7423392c922be3f3c4f7828320092776b3687ab128a1824314889111be1dfc2cd8ac513a30c1c53f477f8c12367c3bf8307198a1d9464c41df800237644cf847f078a0efc127813504a21eac237966d038e0a0404584b5050e464c3c987d32c3e3dcc2ef8b0719a6331464c87651399071e9b193912c3e02b430585df0c52224444990b10fea056c0e581c707a20fdc0ef818314e51ac630c81eb02ca0d0a162cf4b01d23af2127c0010b4600040dd8425077e0f144cf8603284643c405d89d10a1a098404292d32396093c07b83ed05820b1414986b10f41274e97992d293a35184a1184b9234e4b4a4e6c30719ad097e802825f1f9d2716ac48170934347944c6c0e3277125ce15093b721b905e60bc8e9d1d62063c75b41e7882a079c0b2832d0eb925a62f286a2928313fca6b493d85425424049803d29a524be3ed85df2c16279a291d68f2016148c7f649299ea63fe2486c1bf223122f687d919f0b0922cea3294b0915701e47564859a1f650149e28247282252da3ffc60b0ffe4bda429c4e70bd11f6e5b38b5d2d662d8a3e9cfcf1ff247fc7a3474b97e6177c5b146d5aba2038c09b4689859a1a2416444fd8c3213f41f646a3a9060fb2339c02109c602aa321d2d3121a1bba27ed4830afe160c23c910c88db1a8c314889121624bdc5e096b31779113e36895ba800300043d5844f229e13f4236939d2d2e1414b0980c70bd61d7c38294251a9221546ad8d6f088a1824321862489fb11b400087ab089e4e742ed96970ed2545c38286730f6211ac27e88828ce71eaca5546459aaa33ec50d8b2e889f113c23680010f564e742ff8705284a141467d8b2f1ab635bc6a486090c8919be2d892d2889f00043d5846d0e0a5094337871f2ab2078c3a480431ce2113a337c0010f62220a333c5052c261892322c5f10b325aa22ecc31f020a321a236c46d000214d66b787ad1ad911b600081918f62016e3d98db28003199c000914f00b5052e16184fc80b7016c3338001032224f40a542098a6a40620a5c14b00b61914282961313a1052e02d86670c8a00040ec85530c3e1414b09900f0b8a05f4a23815d098613d42778fa71eee408480180ef00be1a74236405b8002052c0c881ed0cce391c17286450aa659b44cf868f08fe11bc4488893200642c43fa805b10a6216488e87db0bb216c425f84bd096208244a08ec120323fdc1e687d30cdd176634788912162403c5d4866f027a17646b7414b8cce00041978191055e267c23f846f2006052c80784bf096227347608ff710a644744948fc7043603ac0748f19231e3d3a0a5c667133e0644b3686450002187cb06814b13b9199e49786668cdf55544554667a59a000453b92cd00020644333870502521914b3686730b1616c40d481a1034a48ec36a866f29d61d2c3a092750ee64a1465c4673a59a000438281290e4e191419782af0a0a584c3d390071fda1d1c3a08673200a402434986e50dee22cc45d88bd0f964ae410389291e8e31447df46678322000496685050ccd254e2ff897092832e8c5698a4b12162e8249ece470e3e1c1427ec2a121ba0b2ca1a874928ca086c27e492f8002064496681e32ab2084410d918f0182029430c81290e3e) (ReplayFast.packedGroup 6 0x22c00a8001085e077c16395130f35077e045861f01e2216428484ed0c3215bc87481df0a1a16a42bf41dfacda1f6c45589cc8117077c39f8001002a566407882c128ca077c30f86190a0a13b4a588467042a11ac6ec808b28b61d44b4b41df802a000421781df0d4e0a2439282a52749077e16084e709da187c28480f128ca000400a94dd2b32186410d81df058e119c25f856f21d22564106857e83bf13b430f850901e20b04a328001002a5374acc842f0c32086c0ef8467008615bc87481e701160da4106858883bf00e40ef42c1800200542179391050e0a0e8cd82c88327104489940f18002168c00a80f10d4e1c94374942481e315bc8d7801501e2064ca1282c7140a45740b741938ade46bc30c80150002398ca128603039e172ca3e85a507c610a432f923324f21dc2078c56f235e000400a821b0c3e03c430c94250c060b1c5028193052503c62b791af0c3203c42738e63284a2564502932f0ee103c62b7959921d246bc95891711cc650940e785cb050608443b8853f01e10a0e0e78e6305920a441f1865f246603c210fc0d1019a1f220c9c50909ce021426984e282df0cfc3ed4157acda36cc6c88b5513b2367a078c5850afe475c286838280ab090c078837707d9005600a815700024ffc02a41578002005410d80550c3e05bc06f940b0c3246249fc82a108261a8c1f6886f2cc21e5c2f484fb2d62485c4dd815712f905bea05918904364fe415084130d46467482594a90d664d1c00288b70cde142207bd04b048610c2047c5ef1c0d015600a80012312104c150821b01ee141402a83ed2266244c1bd832707165ac43918471124e087a02ac001002a086c07b805508de07b48c4841305421eac1f6808f0a26145428694832bae59b495b92a70e0e0b24a85847101165ac490b85850d1e162c44882a105a605bc889897716c905be4a88bd2811f18640b780df221a16243ac90e9011e5ac207bc001002a086c30c861f032603da10dc2e7060a071e378898a83274624150837f1012244c1bd945b09fe5ac207bc01500024624209861f133e1c7cb5880f7127a271c1e540f784f61d148d8405588260a840dd83ed03da4624a30860321e2508c1a2890d00aa03dc2ba8a0881ef186420982a10d4617a40b780df09f60e2c07b96b082df18648ce904b0e4653c4917858881ef395404740f186520914310408fa21a41342c440558c3213f4351875901ee1e1c23b8580802b00040478e5d05ae01543d58505002a03c40e983690bfe25c40c940f18196000472e816f258a16c407890e528420f8c8f2966d05060b24347813d069e224444b807721621f743e840f190b2038c23785b1038e19bc2c285d70a2656743c387a108e64ed48ae401585ae1414237808f0b62000472e80550f564b1442c82c1128a04f40b081570436278c00a842707ca0a0c0788958802b04f4282819f0336005414184b328b10a0eb36868f112242c4387421b867e1d2a078c4d10bc209dc0da408f85ae141402a8001011e03c4a02806d28a24dd405391a3131903c604780cb05ae11bc02a87ab000203c4a28937501c657440b789e9038e0da42c295bf0f021e0c4d091e5124e45d44d382d0838f002c0c9d4d1134105be19f892e81e3023c06580550f5600040788427082a27940b740f193ca01541e58001084a0e6c04780cb0c320b5c3d580f103d605be19f86ce81e313a427a846f08fe1eac09e806b25e63734358821b12b21b8c2e380f1112222542b588df0fda1e5c3ca869d032603fc9c940f19f9e3fe49649008811f0b5c237861900aa000404788590822109c9398375070249d42c495190bca51d2047c00100aa0b5c078846f0f5627a41418411084e023c377896b0b0a179428986af235e0de4834408f8002104421393751bb211bc09e816f070a472c28695fd0972277423691af038e458c04787ba85070b5c000805501e227a46ec846f0f560b04141813d23ae539421383af272241449b183e12b06022c8d2846c850727a43d58283058127a625f84bd00290a0e1e5813d29ca4e4400a808b263239cc9b189dd0506587a4acc5ff234103c63d58dd9067e03c23e8c0ed062e0bfc3e880b51995251623785d729ee47f48e5470f928a2564aaa8a5b179e1c3c5c349e5862e277e17f8ce493bb0bfc60949d98c1227624e6cac914fe2716b598ac492ef0c5c5e749599952177c5cd487d8be227523edcc2f18565acc5fa474b93b618a444890b111be1d2c3ed85df17ee4504aaa94010ee625623e9c50d20dd1b8e530859b183d11ce23986a90b091b861838c2a8d9f1f6c2ef89e717ee10245f3469d94be295c4a18a628d1300f41e09639044e18ae32686e085af00043db899e82cf47f42c240f197ea177c5b2405592ee14144bb846f0c32000402a8427082a0fec1f283e307c21eac9d880f10196038c16b92e50d1243c43cb84e9234217a4894966d0a26279c347892710fa224c36787f50c560234b0f81668c5713142c581678d3a02d40b342d7aba2038c05091a30dc601ac1b482d681e3000402a842707c60f849d8897708de104407882c10b6216a425f84bd27220a5c0b8801105af56fca324171a33e443c359927481e325dc0008055084e0f8c1f093b108de186423f8411082a0f9412887ab027a0b5c032808d096a12fc885817128461454045857f01e2)) (q (ReplayFast.packedGroup 6 0x1edc15685ef0c3e005440b80c51bf23cc42e285ff12b2497c3cf44538f2e13442ff81bb2a7e11dc23c82530b790d36156899e856b2c8c73e8c58855b141415685ef08de202430486291122025400a82b508a62e12156c01507d60d342c582ad0fa21f2204ac8df2162186482a9555012a38da229c5ef08a60c445b444538c1218a444890b10c3241548a09555012b178c04a42b58bde0ad4404434d8bde2024304862911261fd400a83eb0b0e03141a688150972205c78685a9062220ca1a6c01507d6161c06285ef1012182431488930fea5acc88b8f0d0b520be457e8a6d0c9e31ea156c50d23960da42ff81bd082a05940b689592a7e1344156827f07da114c3ed95cd069a151a404c0151012339c1888c4290130054404485996ea39f456e4857ad662f3a419caf10c9e30e2413c2f91921205e05a80b715e120565859443187d202617c8307191d1f6e2ff88168ad715ac66a46219aee18823e8c59b19aa31f417d8d9e8f9329fc56282fb14dd1eee0c092a88f67167c6b94673937219ca21ec7b108790836286820c8f37100c44d4435880e10d21c3c38723c11cfe2f889748707181c39f438187020e0a3cbc1bb16a117661fb85d88db7105c36d47958b1a4d7a3bbc41f0eed1a9633e86a48813154c40a435988120d623c8c7b12d151e1e20088c08133005404c4759854237ea3a8c4171e291d2e30c96248e7f17b495d473788022552396c595284d0d660a183588e3709bc41941118062044238bc40121a91c3e30796a68dd317c431246e38e0a1e82367c7b31b211ace1ff840308022e22358c5f107e60bd2259c3a509651abe134879c8d47031c2f785350c16000427e86248003224c3fa800113fd1a7673e8c688d1317bc666466f8be217bc58245bd84c216f232fc3f3214e060473a42b58c1218a444896b3056a2f3a321c449088e2282310c8d31549172e5698fa9171516963d88ce88aeb17bc2f68aa68ad7367cb598da089ff1ecc67244738bde11ca27ec59f0a0a3522233c5f108cd13ee73e8fa9188912e65328e7d145d12ce1f9957e88e702e44ea446d965a5acc59844679ada5acc6b743eb802a0fac220cc6708630be465c43eb802a57ba1c2cd530f5a355a1c1c383196e0c446194383860e0be4632438186320c0c1878c3e86ff0c1442b4379895a073a075c0eb1d6108a611480470086073a1a8c9592b7d0c1601c94fa85ab18644ac9398858b12448c5429785220a5c01e809084b7104c15084d90dde2504a544055854201520e3c2e7038e0faa0efd0fb03be1bba117c25b045d0b0601e803b0882547212ec3690a11077e87d965a82e3249c3cb8ca682df447c72782ca802b000400a93890109055ea12860303bd022e56487ad15890216045808502ae0972045c08b002a0004042842d082a187c28480e30b4647941a8408b810a097404581578a0a02f61bf816e8117005400080850116187c1828508810b000400a842f077e0f1412e842d0822105404295d125e602f42828369041a56fc4e9966d02ae162c1ba87ff19d102f6000808b002a10bc21683e3017902160008015085e0efc1e2825d085a104420a83fb07c60e6c0458085017a14141ba81b906f21e3c3d68ac51a2e2d546728d4107ee0c7c97b813f05a902f64cf870505825452042c001002a10bc2168411082a0f8c04594c107020f14128847f08de57f4a7b90f92152021405e8383058a3d149648f3e817b11bc1df83c5017a05c41b48930870703a41628eaf25923ad2042c085097e442c32143818002187c18dc5a30a1109760008015085e09741e0937f011640842168411082a0fec1f194b91fae0b6418d80cb1342074c60989e7170d0c6e7a780e701d23c647608dd7033e06a44b5425d802a00042168411082a0fec217808b06364084a5c8fd705b20e0406594ed1d82097419f89e716b90e067a780e701d23c647608dd7012e539425f896a8637000400a842d082a1044157841f085e022c810831b1e9e4bccae883bf04a20f8c1c0899f08fe11bc1c1900323ca4b24164827b1fad0e0e4cf83692b7d0e0612890210e4e1414a748ec101d63c6427791a3200601b44138fd68637094416d80e91d820a3414090191fae1cb4349831b0f210d463829697059a0b441f1835108510c16b1896972a2a53dc33f830486ff0de43d689de86f336cc1838ce886eb2f3c3d68bd2869f34645118b58860b11dc36e42d78b3e3302160c28905950a965ac8d950ffa3682141c9250b09096668c833b16b108ce70e869305b242920fccfcf04b23efa0abd66d02ad079e427866e83bf08cc493408b89ea0054000808b085d059e66087ff175d022e0b3800101160f1439f91ac82cf000400a808b1d4e022c00a800102ce077c0f384ed0e7610bc3448eca83cf077c0b380010116005439d842f078210b49c883e30596010cae941df81160054000856f21d2077c2769639085d077e2b790e9235e022c30f84ed0a1216c48e584c50a1a44a4022939082cf022c00a937f000103c62cd8d828117005400080f1085e022caf183cb02ce1cdcb1981f882cf03c404581df1c5a025c28284bf09da0054000842f03ce00f496d816683cf0054141800082af1eb40ab89cc83bf022c00a800101e210bc9c895e30796077c38b871b0e76079ca89969683cf0b2c8c983e7008209a41ae41dfa722) (q (ReplayFast.packedGroup 6 0x154607880150002021462e855101e200040634551964a17c4a1787f5112607b42a88ba083130fcc2f8860b0802062431382f50f7658f239fcfa919e91b3e3678d548aa3182c3138b3f03123552078c0f100022aba1d3c079074e0652078c08503da205c000873f01e20f2e3d68d9081e300045dc80010e7e03c430f83cb0b8d03c607885510f6520ce56b8fa9171d205e0008d94902b2cfc7d48d048de702dc2f794411cfa173c3fc886709be1bcc6d9447383da0212000c08503da000452a8001159211cc000808b08e61ec4000873f153911ce2398001002a2054563831114e1205630f84730bde182c31483cb8796224237eca6f1cfa2902239c0010e7e0054537830f1539000623980010dfa209a351c3bf232111ce00086fd00b61bf4000801508e61f041878d6e88e7021400086fd102a00543e0860b0f5617bc3d8840f0d46453cb068d5b220611cc09e813f165e347cb3992252b1d1a8e04280010dfa20543d580150d465094878967328c2508c37d967d026e130438ec71d2a711a8e00087b10dfa1a8a40ac0150f82197e32f87b1061630423e0cc910f62319a37ec085216600022eac5d50cbf0c2c61745d58f5a0bae1858c2a84d332443d68c8c84a7104c12982690e3a1b3414982ed05d6018c8f082a703a1166e09a8efe800300040c7c59b106500060008311002a063c5bb40018002063c5e745bd90b2161e1888b76831f000400a818f0a7b36cc1888c90831f063c44843cb91be42c44ad940101961c2c04a84e519bd063e156899e800317bc0c7801500021cfc1a6d6171751000644890b10c16453400081bb002a021430190f128c2508c726967d014602941a683cb1a8a0f5620b917e8797256409b434d912242c446f8e370ee650043859555027a180c00a9673010a187c1a6853d079611a437e434d802a43c4b3e942328c20d3409b43cb8b7a47ac04a42698f6e541c2608245047a0f2a000c5ef0002063e72b860b0ba9000600a808511261fd4000956716de521c56f4001913a211444987f5112242c400a80850e7e0004316865f16b2063c2c340018e7e00020c7c89111be50043858e370ee642c4aaa813d12b6032c8718245082e17bc30f881722262054154826907aa09ac3d09553031d1cfeab380848bab328c31445358472496c6fd44ad8376105c19083ed054e45cc3018245048614741348379095a1c043e0418f8bae175449f89b083130fcc0c7873f1cea1fcc0c49226831f429c1f9873f031e39d202dc61f0a6a491c02d48339946395a2c3c60b1122161c8588b2f1c2e2c82413cbd30f622ea240bc8911126227485893710fea211434e862d0cbe2d6234ec69d1661205644e884511261fd444888df21620f3c11c89610a9e2cc44bd8b16887f10fc1d691be90132d941018b768b0f224444990b10fea453473e8c5684b3167c6488587258656641fc80b90ff21fdc68c8c2f104a20ac0828203057e09623edc70b299d166e3058e568b0f153c2bfc7b72585153e7d48e7d189d11ae7d48cf287d70ecc8c443df8f5a2d521eec61905aa45542f486af08d611dcafe434d8c3206ec2868601069a160c891857e82cb518c73e4085810a33342f78165010a0d041f587ab002a33a453f8c410c120f7458685871cc62e1c3af840f07be3284a838cd50b36440c09f830b195256645fa43df881e06e43c783f506162fd4acc8ca929760c7c1d08801100e0f7c414918c87bb39f423987f719aa20ac8a785ff061632843ce8bf50ebe56642ec8ca8868333943d68ce8857f0d041ee875f2a4e0afa042c0850bde00542a745a9816a041c43e864f0b9e17343fc87f710ce21b426f90cd0a51021604282f90b511f4626382d48b530054648459f9a8a167c648444d8fea11322cfcc252299021600a80850a9f0be463a42e1836e0b84a174085810a00540b287ad05f23232042c3eb010a161c042854f07d5059e28281668a9f168c2cf82f90a9e29ba2cfc2f916ed153e17c87ff0b3e141463642db881a1e3caef4085810a1284062861f0a0a0b6c310952a85b7377c4ac84e909ce3bf416d8f12894302dc05a8afe82cb0594666816507d612842f885ed0b5228e455385870a1a2ac452684530a9e162c4b147c9a9be36422d4c1651b2a0fac0b284a10972161c2d487b30aa2252a2d4c1651772153ea1e9310894305942508aae8a634af4a1744a182ca3654298861902ca0fac250854e8aa350c45dc454f87d605942988015042e11d45dc44a18b361ecc6c1943109422ee2298c165002a365463a8b3f0c12510225cc5f1167d0b5e16b8f18869b06ec30c860121523934268853085af02dcb2c42ad88de02520b6c30501210596156816d05ae4c34206860907d618841a687b70bfe1e7c37d84c10f3a1d9c37896372a0e17bc30f86291bfe2244449877310c612e40b242d785ae29fa0b6c34d07d61edc0b682ad0c3e16a225cc79708a6131c91c84df0aa2153a0b6c4b9002a209c156861f0f9217141f5834d0f6e17fc3ce87670f3e1c0437d824d2a0e12e400a85c7112217bc942877302cb186423b809528b61f440de841502ca05b48d0832d09a24cea3e8c0c51e3202d417c8aca8f930fac1a687b7201d12e61f5834d0f6e0ab430f84b90b53180c2d48e628b7b186404a8e5b08ee144c13545a9a152154480744b98b8e224c43183eb069a) (ReplayFast.packedGroup 6 0xc64616898504220b2ca34870701aa542a174c41f01fa165430f8175173a050c73985bf1f3905a61508e09113a211444988290bde1c3c0dd8993063205a420d83ed063a346430183ef129a3504aac833d0dc505a63c396ab1725036e0c98085083e03f418985ef0e1e0acc0ca816905d254dc18c80db18590ba65b395b306321c7c5e841698566064c042841f01fa3824189889310d617bc387819506ae0ba40b48c2e85d30ba417e83ac86af064c0ca8085083e03f42f7870f1c122274422835704be0aca1abcb930d665aaa17ec321076a08441ab951127590ba65c482fd16cd036e38280da856706540c9841f0bde021407e8e0911261fd4a43831315de0d6c17482b307422c3c18c890116ad0d6e1878b0085d3107c07e8e0911261fd4a4385ef0e1e2b842ca860703da2c3c1ad82e88743181c2ca83a107e62d621d0c627113a21141ff8423074a3512159c9930566181c2ca862711261fd41d083fd08d62c8a1d0c627113a2114b5582f507e62c5a159c84b05650d6e1ff82fd16b2189c44987f506420fcc85382f501fe0e6c1ab8211185d0ba62f783ff0566181c2ca87ee856734440998b4e832b064c20f85ef010a065407e843d061e1dec159835b18ae02140c9819505660d6c18985ef087a1dcc187830305d231021adc3130bde255c385841f01fa10f43bd870f06b60c0c6548b9b1806106c4c290ff28d203521adc313083e03f42f7870f060606ec1728b8702d22fd2159c1930cc6224c3fa9487061e2bfc0c9841f0cc6224c3fa9487010a03f42f7843d0ef62c840c9841f0cc6224c3fa9487010a03f42f7870f032a0c841598adf12da2c32159c66311261fd4a4385ef2d660bf41598705115a2bb21a7c3e706b50ba63a88be4849f2c841278d30856717bc2ca8e191126107c30f87bd16aa453c1278d9e832f02b426a88ee832b064c331889d108a26a4042841f01fa17bc21e877b19e2198c44e88451352224c3fa94870bde021420f80fd0e1e2c5412f8b908327064c6b78085032603f42ca861f032a065c3de8207a29e14aa0cbc195032e02140c980fd0b2a17bc30f87bd0cc6224c3fa84fb0b7a1fd42f78351040e172a0cac085032603f40cb81950882198c44888df1c4e347c13acc6706160acc60841958bde02140ca40db854210640dd90dd059602ec02a83ed05d2036c3c64197810a064c07e86631122237c71381971a3e02142f7819504bf10641bd42078bde11b440b4197832e02140c980fd0b2a187c3de900f133e16fc23f8519097a129425884bf2032400c7fb8ec112de19b49029214832f1c9c042819301fa17bca2785950c3e189c44a87ed11261fd4157834f037a0e84382864514ee16fc80387410e8e402480286e50cd21a4c37b88bb116a1f2c454820704ea59ec12f81972baa0f3213acc090d8a1ff4573419780f20bfc13a81971606041c65843a1a01e170c2df84a5096212fc25e847f0a32400c7fb8ec120321a5c03c92312cad0d3e2f781958aa203f20c9c193032a14f436c834e86f7180c4064195810a0d3c2f785a3032a0dec9ba86030742105485494fd08a90e863b1859511420e9c1df9189060e17721bdc195010a0d3c3b185a30bde181c2ca8627112a1fb41d08d4507d6149a0cac085069e1d8c2f786070b2a189c0ca85ef0c0e165431388950fda3464617860306f5065644a87ed03290eb67398bc0874f2d9ca198c048743050c1d3437b82a235140a183a11135065603c8d19075a0dec0ca814117a50d3e042834f0a9e2d643798c908a9f546c2a7858716020c2c57787b729b9161e2c38e7d0c9e541c63f454f96b217bc2a785878fea224c9a88daa8a4f0c5c17f8ce6869f149c2f780990b2a181c31288930fea0d3c2c38b59185e4a04a6e83bf01fe09022c3c3171b650d3e2ca834e8a4f02642ca80850c3e1edcb1b852a8327064c30188610db2149c04287630bde0d442c38bce8a4f1b64331889111be17bc04287631c4e0d4442b8b9b28465184042876306a210442938b868db302143b185950c3e1edc2dece630ad71b64a114527854203dc486838a88e71dec43b437b832e065407f813d11190b5e1888b54849f21ac3fa85950bde142c083864f28ba13542934193832607b416b837b0c1216542f786231122237c713824f1a825acc654424f85ae0dec2f7824f16aa5acc586424f8c1216542f7862311261fd405a92810eca193c07f8473049e345a239c3b327a61dbc2b5437bab36064a16bc085116d064e30485ef010a22dc2ca83510c4e224c3fa8193018a0b5c3db85bc8327021445b85ef0c121654313889111be389c1a88b9b010a22dc23985ef06a22f3cb598b8723120a840e3819312260decb3096b10e46249a239c5ef0c121654313889111be389c44987f506a2194423980b50c9e58dc5cb48b78ec202643df48a19a8636a45e885952865226e86590a890fb1dec701486f8ede4f4a42cd1971a3d205e0f68b028f772f4c6dd8b9b0ef63eca3d9d461234e508a2a8c351175111ce1a88e2715a10d4620793ee81e3389c5cd408580022abc0788001018e02120c4d1e10525021623980150aa2000437a8015031206ec042860321e23934b3e82a7014a0f541a846f598ea0fc45dc8d2d0c16100437a455181e200046aa418980022cfc00080f1018e00042a88085031207b400a830f16e5)))) (q (q (ReplayFast.packedGroup 6 0x150c9c281d50376500c9fb86850bf6185481985030cba48cc96885c10daa56742b7856d24e90d462fb9614863b0c74562433d8b02161428990e92a650cee1a59574866f0c0c54e431d86322a72184c70700a50bf615084172b090afe2c787de849f57fc7498ed2840f1ddc54e41939c8209849df80208287037419b400d8cf2003206ac30901aa165400b81930286093c10380850c3e1ef42de424f8f620e12103c0d50286064c00b80850c3e1b3c3de8207229e59b418e88930fea355459f8a5d1b05081e25c831d075a21e419d4191882a0dea0a1c085002e050c1038d888287064c00b83cb01aa050c20a819306f6005c25c80171b220c7444888df12860afc00b83eb1999050e0c98017010a093c6c483cb002e165430481910b920e840a18b94849f064c00b835101aa0f2c00b8d910b2a093c3bf8942849f0bf42ca801712963334096824f2b2a0cf21a8c193002e03541e5837909720d4418e88911126237c3fa894310660fac5bf4379976e2cf42f8835085fb0d44127c0171771064e00b8d9505fa252c0c9824f002e0de40428d89074e39cc68289a9108620f4704424f83260bf42f58017010a36242ca83b30f56031c4a58bb90f3a4e748a78d0518ea050482e876b05f2200c1148ccd0fda093c4958c1a8767021400b8d890b2a17ac30f894b076635541da812d14ee1bd21dacbb9033a34121d9c7b70ad61e721d0d4e11a590cf60a0905d1006341460d87ed1255050e713814308e50bf618482fd002e0de406a8595002e0cf45dc42fd802e36540c9801707420ecc06a8595063a475444987730ef621ac696812d1b060c4c60d875105fa333417b8c7487670e8400b8085075b362418e889d108a26a468243a1802e02146c483a103210e9e00b83a1ab363552184c0171b29064e00b84b90326107c00b80c7002e2cfc042801703260fcc6c48595063a224c44e87f5108a429c7d48a9301fe0e8468387a31a5e29dc3b78c7727a60ed41848c1c8743224c3fa90a701fe0fcc44e8845152629743c8839b102a34b44378d828327005c25c8192840f102469641938326081c00b8379ab36031a0c9c01701aa0afc6aa80850c3e16540c94359854e008219dc73f16490afe18e88930fea2052103c0d5002e227c5dc8d950b2a0cf20c9c7b7040d06461a88bb881ab02146c4801781aa005c0c880d50f560ceca1286f10c064e7415f80170f62107c0428dab0f82165496786070f6217bc3128891112621cc43182f709be33a426385d10c3a387c38f80e1027a064c280433b81aa005c3d887ab0bde02145ac8dab0c0e165419d435790e2368219dc6251be2224c68c87f5229e29746d042bf810a035400b87b10bde36ac3878bd2802f0afc00b805b01a90afe06a83a702d109d61ef8b5884b339f46464253a29e31f20b4c01702d2096404280d512061eaca128e630d0a1c2412996070bde189444890b101aa0dd470590cf07f6102c06596830681096600b8169010a035412996070bde1d8c02d82590c4a224485883751c16433c8a6840b0196351407b834084b30cf41ba4169810a035400b816904a716544814169ac0e240c1ba85ef02821894881889307a2103c3fa8de916b1059e37583c91f2d05960a1877b21a5005e1ab80d50f5602140b28167256235bc3e08d632bd61eaca1286f11cc6180c0dd85ef0c1202dc3128891112620b443184df098e18742f4915502d2453c28b8017002259f41bc416999f60d6468f82750861059e1ab816502ce35bc04280d50f5605a43b1424fa84a1bec7318253232105a62ca85ef19222f4c0a087ff220633a4203830b232235141dc8c2e82cf021406a835702ca17bc0b388272bd60cf46b1416781aa0214b0387ab1cc61d7ca1286f10bde1d8c2ca81692a0e189444888932162218c435905d2ace2efc9e5816682d3165406a80852c0e1eac2f78625112242c4416905d16ee2e44185835916ca56645cd4165810a0d5c0b48dab0c0e16542f78165192105a60b4808506ae17bc304824f0b2a566ca3189fe849f566c6b14169810a03541ab82bf0b2a581c2f78169104e093ca31869c849f41740fdd21313fd05a604280d506ae0afc0b4960716b21eac2f78bd30b3e096420890fc82d3021406a85952c0e1eac30f81692a0e4b0c2df81fb1b761e243dd8fb320ba1dec127880082d316542f786251122224c85887f520ba05a215fcd631b561eac2f78c83178a2d3473e80b90fe61fe43fb90b1104a20aca5d8d372b32308c20883f9258610a4687839b0406041415f833a82cb05945ac4357810a03541ab83a10f564e742ff96970ebe1c14a1283ad165e356c083872c875b03541d3c7ab25610e863d592b11ac50d6e1f193d686af03543d5939d0bfe1c14a1280850c3e586c2df809906ae209c0a08f9d046e0324597894f1ab50d5e06a87ab273a17fc042861f0b7e586c1ab8bd301aa1eac04281412bc605d47ce43578f564e742ff8705284a17bc1ab8bbf0b522b7a1abc5ef067b05042079102829b201c473814c863b181c9c742e980862822159c31118cd04b6190812d253646941da87cc83f705d411b832107665664aae41958c3e07ea0c9c4610ac105a656f8fa91721036e15383d481ab064c0ca80d5061e324206ac193010a107c07e83130bde1c3c159819501b6220c0b482e9054206ec20d93170e06) (ReplayFast.packedGroup 6 0xc9e0b4937500ee02c406a8a55152a5384564416981aa17740b482598f622b220b4c5dd01aa05a405880af00ee295412c8a770b5109662a9961b07fe2ae456485ed2d45065654794e1156105a605885530173187c02d87bd032902c60b480b9064e00040584169815e01dc05c800102d24b143c4801d123636244918daa82d3107c2928169157906568a78194800302e42c38259064e000212cc0b90b0e09642d2800085f70be457f4259815e161c03b80150002508417d8b5504b217bc2b542fb92460bec6484587810a02e42c385a58f56490a2c3c0850b0e02bca1085df12a659b22c3c077177115ae3fa88930d1d02e605c80fc8a4b035455444ff8bde177a05cc587015e02e400a84cd85f21f0205cc08512a602bc05c8caf0bbd042e3d88bd2817301dc05780b9002a042a219cda10b3235fa1a8c5f10bda2b621a0c0d5149d0c562f885ed1689042e17b8b76817301dc5d440b181aa2af2057c0031941015e3bd8d80803302e400c402b8c165102001c56f00ee000c5c3802b00ae541c66a85990a0a330202bc34119ca50845868ce90be2182c8a086292882224462090b101321564aaa402b864e0d04015942119b62c3467494e10be2103c7018ca9086658f2015c3412842254c18a860b0782189c44890b119d2103c70195550ee604f404a96af21f632a4aa894e2800715bc03b8003170e00ac05787ab229e15ac66d402b99720054af64003805601dc0018b8700ae027e2d28cb880af15bc65c8cdb0d122664200860b03721c9c31394392c7a224c02b81450292218c4358ca9274e33a466a878f1c06301c28587790eea4b0404f86e70e2a22fc26687c31072190c29280b10ce21372001c077170e182c2a9856f12a6266465c8cd519d210042f687b11c06189ca1c963d1126015c3fa9421161a1ac4853961501de261c085809d00050c562f885ed160d00ae2b7807709fe1acc5c3802b015f336c2c68cd5274e33343628ca8805701dc3598b8719ca15bca10860b09fe05f465c84010cde189ca1c871711261fd466d814913323334586903f06a202bc358802b00520c5441883b08d8b17bc34b46b9876e058c3c183950d721612359c01507011a5e0a492908abf05247d944ff89fe32e203bc58700ee157c65c8e5d0d2745f42e14679961a512c620464590f2512a2afc0770add005e54480171a0501de03b8d1900ee191404c855f002a45f4333c7890cce0072334c01d1a32199e3bd8cf08c8b01dc322865d0b0e01dcacd8cfa8c8b157c3228e5d08ea199c1e294c90ec201dc3348b14865b1d6c19646678c8a01dc2af8e5d08ea105421687610cce19a630394411899199e17f8ae48cbb34643d68d168c8b01dc2c38cfa8abf01dc2a844cba29e049c120c3c30481119e17c8307191910362ca8a9c87074be482841019ac6164c6a4407780ee161c32e810108ce1912080cd6f0c8a17c40db878f0c1210343338015013219e433487ab2d2e29dc4e5875f018e356cb01850b0dd20e0c44888930202237c43988230fea21ac3d48dfd0abe132c2648de90a4a1c4402f83d30e9e190a33cc77311e62162334c5f11bfd199e30486450be219a43d587c1229e512c3fa88930ccd19a632286092882319a322c6450cbb1054872464f8b1a2d1a322d421165d01de2c3807701aa17740c88a408bbb035454e40778b0e01dc06a87ab0b96453c042861f153a586c2df8aaf15721414a6e8aa50236025c530807d2be9172e06a808a80ef161c06a85cb0c12021403b80990ba3510453540778ba2103404285f10c3e177455780b50cc6450c44b87dd0e5601dc4e3914f2c3517762e8840d0c1217c430f8c07250a189c3bd88970fba2abc05a872b00ee271c19b92c3152917462f889c48b97035454f85cb0f6e537417f8a628b9703541838ac68b93163468545c399b632a42048ce88b7b39f453545a981aa0bdc53745878606328418185a50606161a2cfd43f290d161e6748ccd0cc6224c3fa9487161a50842b7c0d514fd15ae2c68cd48ac31ec468c455181aa2a2a2a7cc7d0b3231b22a1c0d5148114f63bd8dfe8a6b2c047138af486e718440a4877b06e514ae9f58ec90e91076e0a4953d03b5149e0aa8d8c89f70c7c116922d029254f226ac009000a05ea25fd0071d7606347b744b99ed63d7c0c38e9c8963012422d42659dce42341329052894b0634757447382fa50643cc446d8e0e1dacb37446b88ee146a1adc7b7064e4dfc1ad842c88ab17fc3b386e2864f1edc92141658c1a059208bc327022e4ef2220d2132aa90fe620790b111be256caaa80cb027a50a4a4d83f88877338c69f822d185110c66d887892aca00721eac41f07aa34521fcc4170a6908a630193e504510fae1f383252a150f7e1018c0087971ef41e543d5ab82309a1e8c115024600821e5d42526b2398a0e5c5ff07ee4bfc0e580ff015a152c3c990dc876b1dec54a4345888a3caa079d1890542104c1f690f128c2508c079834510ea138a1d9ca2d075228c20a6c14d24590eb61f1816e874f39f43f98403087639421d0c31f11e10c76560850706390de647493d8863b2b0418e843906f20e845568a3f14fa2b1c9fb86f10f720e9c400931128be294a1d3c0b50fea218c50d8a89229e2adc28184dd088a2a8a1d0c43913a10e16397873520250de69e184110f7210bc21c87b9244a)) (q (ReplayFast.packedGroup 6 0x512c3f988df1c4e34c2170cd9918fe181cb34944283bb31fc17b8cd6825f2d1c038c5ed025e0774170860900e20c8ea1f958085c3000c19187f511261e540f682e1064a397465d82f918d10c9607e87611d4d0b8600183230fea224c3ca83250bda0b8472e8d6e85c30fdc6428cdd0ec234e414e8e49063e1014170432599fa397468841dd825e17b40f680772b021fd444981dd11050c8eac08e23189d04be8be8323025e3974597412f83da01dc2f68b590c120d6431388911126237c09783250ec22c2458e8e4505b50c967138b20864707b420f8af684e70ef4a0e426d9c4e42b44a641fb824e2d62097c53515f5049e3bd8b2080e307b403b4003824e00640e98003065e01c4058860700ee04bc0cacadf086e2ee2097c32f025e000e19780710006049c0588019032a074c13682f700324e9c68f81fb245909b619780710162006409393a718ae538464841958032049c1e08e2b07c2109a093c32f00e201dc0ca81270032508456f42258aa60d64b36963d02922c820cac019284259b41978071000602c409380192842154c1ac8216824f0cbc03880b10c0e154c03b81272c3a510c5bb4127865e01c40018127016104be038807716ed049e2f8802b0aa60ad410b40dba45a3512038c0db0ede00640938071078604bc715949d069e0f841928323043211c41c582ee82bf348420394e102923e346ae40db803250840f680db16ee036c57f86a101b600649fc8c6681b7036c0af81ed01b60d440f68bb90ad639f20afc1ed15bd036e015826d07e208945a383590df200640af83911642094419083b701b6058c0ca415f96b217b40af826c844b00ac5a3802b04da10041f8860b0bda442417a889107362d644db93711641057e305815e832b0654112426d80324fe4597421d912226dc9b88af482bf26dc314412986d62c82038c01900e204a40af81272aa61dbc9b7835f295e0d740d483e106461534a65803f0715057e00c942102be0064038826d0c160ddc10e834104e6153a1bbc2b500560d663278b4c856b0ad4641426d83da2ddc1858b6482bf0064a10801927f209b4305801900e204a41ac94432cda2c845768b2f080e0e8c0af435984da2bfc3508c6684db07b41a8826d069b171c44987f5285e2b7a094c321076e04a21a0c21d04e6510437c42b58b1a31f2139c5e1018a4312136c1ed16ed04a606d954e82470c4c1878ae280e304a400c807107820edc091895304da347c20394210d0603144f6939084db04a43508019284206ae1878afe82bf0bd41f8831317c904a600c8071078207b41a64123803201c41db83c1073607b407e94210246162c1a68129024e554c3b785ff035a15342a58e650d0e14441ae817b07c2498c1f541298b1a193cb0184351a61048e00c9421078203f430383b70736048c0948b19080e0524367963c8253181c20086b11642181c0a496710e6d048e1e08b7c823f052439b41158b1a307a038c1ed003204a40d981b5022a048c08f80db00e20584338921d0c921ab450791c2823f07b400c8129036a047c19f83590d1d036e190815f01b60f42038c17b068201c41c1406b80d6551a094c1ed0032187c2c5812904da50840d582b527f21ef476082731fd10ad64ed82b522120d6644987f504f106ae4a981272aa61dbc0d5835f09aa4fea136c1290032187c20b832102be4e9c06d83d127a61da40d581630b7611fc872826c856b2ba4a218bdc84db0c8400c815f01b60f44112802329de4afc20b82d302fa187c1bb8a150d2209143de8ec11fd223547eb41298b1607b400c918906b25084136813d0252453c7608fe9018a59b4b088f1901ca50da136c01903da162c8c48359284206ac093812302523b047f4966d2c22182c31388930fea09b413cc2b517c909b613c826d20324be47e343598c3e0064190815f274e036c1e881ab02c614142dd40db8382036a1a0d1c3075e01c40bd921d00124c1215ad44b15d906562d88089036104b634e8d56817317b43ca850b24e1022ea94879c80330cbc02b80190116071c172408b803203542c08098803300643d580b901aa02140458259229e04b42bf8a9c825b2af430f85bf2c3629543c48175076a157c54a4019810a0ad4555819501720354045832f00ae541c54e8019025a29545578ac9074e290200cc0b901aa0654a838085153a022c739858106822aa400c8abe856b0ad40ca812d06b10ad604581951ce60ad2256ca8f146639f45334019947629ac00c8a90832b035456480b901aa0cbc02b808b010a586c3628a9d06b215d42018a55032a12b46038e030fc236bcb1e4195810a06542f78e03076a2af21acc0850116581c06a866f0c4e224c3fa835887232c845ac839115d91b3e2f88b2e832b035404281950a4902e604280b90d8b4dd406a80850d67160455e42b581aa19bc04296070c4e035444888932162237c3fa86b30b7a0ed40ca922d1c6e0ad22dec0850a4a16f451d46b3949a28ac73e8a448d1316542c0467187060eba322c6450dd119be2f885ef147116a6abd8892849f57fc1278e9312ca5a522d2c30f17c5161e01e96488b03154c3c4801d076b0ed456443598dfa2aba193c35929510a0e30188db2cdd05a6141858081170cbc0f68057816202bc03b816901aa0c9c3d585530116541cb0d8a5508164b0c55c8a9500ae2b221ffc58d154d) (q (ReplayFast.packedGroup 6 0x9e61db84f083b70c7c1cf81da83cf14540f340b98b1a02e20edc40703b5091e20b9286844b0f9c19d42238aa62162015c61b0055080e042852483bb57dc23941bf8c4252f20cac05b25590556200815482af15d418e40018aa60002094c1bf05f903ee0578c9c804b0abc0124057865e015a058c32f0161035607d832c809f05f406a404d8376055a015c5ab0f890036018800c8053009401481d300e20134015860b0c52224c3fa800318ea2bfc50d8c4c809b000c5b58acb16e61d945bc402b8be217bc57c4025825200ac01285050052074c16b4025825200ac026804f292a0092027c04d0052074c0018b15005200943db81d30006515c0628aed2156080c78f404d804a01340948029009e0fd40e98b5516b2074ca6f8b0d08265654590836b1122198c59f404d8052074c59a802903a6000c026804f0dbe2d5413c8aec809f00a40e981dc809b47049b98e5f0442088c96c804f009a00143248e68825300a40e9807117a618240ca4045aca62eba014c02918fa04a402285ed005200943db93890bbe3102094c029191a009402285ed0052177c620940b062e2f9208dc3f7044901160388b770053046c0128045005201c400182290f6e5254ab39673177e3f1c7a780d3015e080c5f6411b80520c446cf404580e200a45df860b28822d1a014c02500e200a43db811b0376180c878949527125a64a128e631d4e59ccaad8247014a1c0437d80451e9e034c1ee85c2808b000c1148b9110122d945c380451735046e01280290f6e0314170402980520094038811b06222f3c30585ed1b6604a42c68763055a4442094c5ed042e3394a0582ea823701c41888bcf0c1651045aa40298252009408d817d00065184878849f058a1edca4a9567284a398c753955b0e02513412380930dba00a2162c3111af909e610186bf1f8104a6012811b0252508c07f90f1015a0bd42f685990ffe09e4a058ccc84f30c2c60d41298236508c07f90f1015a0bd41d7411b80e2000c08d8599175e0c04680411b823617b42988b34823700942f681290f6e046c29880c521560d1459f411b8f6e046a112c5ed021a0b12094c5ed0a6200940388003069a0e9c112840516aa17b4305862311220fd4449889710ba1fd43ff8531004a19e4209809508c20e4413c9595025108962f6860b0c46225c42e88930fea224446f90b10ffe14c42029555169a38dc20782250aba2d5433c959507222bb2202c5ed0a622d621d3c53116290d362f6834c872301f435f849886470c8c15d8f1c86473b0c82043018bda182c1918b3485ef2b6c2c68ad8858b182c2d4862683c3237c5e980f1178903b630585ef12750116116903080533fdc7609019058a3f5a012c1e118ce0bdc30583910bde18a444880ed03c200940908071039e00a407e9107008a35bca1889ae805342c45d4860b0bde177c65c922d1a3e0c2c6b783f9182100960f080ed004a584c0018505084d0096202839103c232bc038942d0c4e225c42e889310c622448588ba91396356c05b8d6f081e301caaa895b019a0254230846f1a920fac1d3830b28fe125424b80250052229c180440583c20e44076800304521014282800301da109e30f83ca880b128c07e861f0b7633ec6ad8d4907d602dc17a80b9067240da1f5cd5b088a35221d3cd5b05ea35221c8c1e11aa90bde03881e11751057e0af8d6483c30c3c63a83910c160c3c2f782f7074e18a41f785ef0802182c448889d2162211431681e11cea04f40658c5707360ea42ef8be52b1e31021d3c5ef0c1637dc4a642f7861e0bda1c8c30f074d0d7e0b190c68247182409142f58bde11142cc81f11126188c2e785cd10c907c6431886b27f904b62c68d9e815316346c14033806607c405488c68247100c17a40ed81da048c038812d06bd0b868558f18825b17c4a96812d285e0b820d5c5ab21b50556207840b1975048e59780ed83561a8403881ab0246032c00180c5061e2dcc5b58303016a286c5b487f90fea13bc3ee884111263c2c076894d0b8e12245be831916da2dc49108b74822f055408b435f80062e2c5d0876517550876471880111260d7c31341238246319c10e802b02460e4210ecb2f024701c4091830f0d422dda091c071018a0fac2008003061e2bcc57c8b0107de17bc2ef866312ae279c57881232c8e1c2c176828104390fae1878aca87a3058426c43af80e22ee21d3c07116ed0e8e2f885ef15ad0e460388ba887071fcc1bbd0b111be0d7e462955485ef000c626411f873a047a0e6c139037e49aa026c04d1d9200ba038c07105ee07340e98e5d018a1d843d241cd80e20bdc07e85ab0a1a057426c8003288e035c13b9451035a06bc0e68087078d0d0628685ab08ca256217bc2f703a601c217bc34105ee181c001835f189a1d9463a435f8be2000c63b8c4f069f1cc4314434195fe0bde303944105ee45f42a9812711150c961368b2085ef181ca208b5885c3000c62e8765188907760018b14825f106c0de94230c0612740898e4d054e0fb49a5864112290476004811d07b2073a038c0712ce6511c87886031c9a0294a11811328c206f4001861f0c3a11d425488db05060f2c3a28e6280e301c409782e11cba07b403b81dd0c121d9417b944118bd0bde1878c6e83bb07746ae42e1825e01c4170860905ee510463c42f7a2fa0bdc2048c5285ef) (ReplayFast.packedGroup 6 0x237c3db8ea701e1027e05782d703ea000401485a3013d03b60578bd28163182c000821c815f02bc0fa8103023603b404c8157016232e2076c00102aa58dc01480ec82ab000458686a11971046e08181f5023605540ca815780021edc04287be82ab000408d8029020603b208dc0af03ea58dc04fc303013d040e057810303a615ba081c001015e13fc0e982e0815f0004081811b02aa02bc27f8157040502be000804f015e29d43b28a2e8237040c0008029013205640578b0d023633520acc00100520264b3684ff0152085a081c085009e1d8c0818a7f02af0004027815709fe0ffc10b41558002013c55884ff1501040e04287630c06182c0dc81f5000200a42d186e302aa1d7c114878f047a02bc6098cd5199a266465c858d0a1602e40ac9439087a301c96084470892040c3bc87750dce087c323423d800213fc06980a912961f82114c085000212acb34821719d107d60fa8bcf045207d45e9823d0002013c0578a4716fe1d940e98acc847b013cb5989230746074c526422983ea247c0429607000218a444888df00022f4c88d8b86840b1e5c3b141f5845233a466680af010a00043b281f50ec62c220fac0010cc622448589555081e17bc4f391431bfe1a6c02787750ab629fc06680d1047900de06680d10002198c44985ef081e1e3c0dc83ef02460c640fa80e701d24ae445f87c310720a7c22582050f8e0cc401b423d800202bc3b2823d03a62c3211ec001037217bc305866311220ddc3c792c1099242c4aaa8145112621ac0578765161a266466a86030c862122114c00109fe1f2400084ff060e364a04fc001013d065604280fc831300045678b8f11da0b1208dc0010b1a046a0acc0010f2a142c2c692768297000409dc5d3005104b604280fd0c0e227c0008b2f069e355208ac2f51481042e0008b2f1752356cb01811a818f1d7c3f284dc817b28d450d8a96810b00040428015005102c60008b870d422c3204fcd5509fe2ea202dc6070c52000604f800100b5027e0588115018e1eac04f80bd0216000418787c0818f1eac058809f017a042c00080c70f81042eb4b8705069625b2063c0010f5602c48a780bd0bba027c1ab947706b102f605e810b018d027e05e809f00ee042c04f8077018f02f40008ba8817b000430f81950f5602c48a78001013e031c2f780bd0f820054b4b8705273a545c1ac8769284a176c3ff814b015d02f605e81158162508400c40bd813e00043d580b105f202bc8a78357017a1ec42828432817b00043d580b1013e0be40578357229e588a058c001013e158467d4001817a02c400087ab06ea262400c40bd81621eac8a78001013e0064a1083c1022a09a48c88099015e0c1c05e411580021eac058809f0032508413a944b0fe642c497b80af0d461752080c619067902f618a812d0ffd02c6000809f0cb9000605e81012a0e027c859807700ae0f04a1080b10c0e02bc000961d15be19145bb90d104220daa080c0bd013e2e44ab38076817b02f4a8390b300ae5084b3683c1013e02bc00080b10202434410887ff05fe0452080d66d05f20ad43ff40bd813e1eac08082af2ace4e7404c80bd015e17ac3ff4101813e0404ab382f9015d040604f8c4c817b1724b1b8c4c813f187c04f80bd0329036e3568394817b027c2e5809f0f564e249bf80bc813f092412c82490f56027c3e0801501325a5c382939d0ebe50942ff82fd02b20cb43d88da0813f092404f832f0f560abc06380b70602086c08086031cc65094114812f0d0a1bc437d8189289a1dc409d86db01b6141421987b12c25036e12486650bde0cbc31288930a0a218c06d87d109bd036e2f780fd2c0e189444888932162218c26e80db0f620faa06dc0db17a50626a1286fb283e130438e823d0d9a0622080c249013e0c0410d835702021c7c0168505061e584c4ac834109d21c72080c0c70bde0d5c17e944b0fea224c07e834d0a0a04043d88d7e86b3580c3d8966886af0bf4322860b0c1207b45e943018492197a175c6070c122afa124d567013f027c04c801504921eac17587b12d2e1c149ce875f284a17fcb34835705f90bae04f8099002a09243d596970e0a4e743af94250bfe0566b0182eb165d0476a23815902ba047204fc249013e09242664259809e096217ecb2f0f622d62124c7ab04920bf4b1b85a32d2e02643af8b0d065a335217ec249009e29fc1248c41292a0c2c5fa42498f560924b1b85a32d2e1d7c04c86072cda00543d5838325620e4450d83590ffe2b7a124c249009e0bf417c8a6e85fb1eac9bf4249809e1eac12496372c62168cb4b80990bd61d7c18080990c0e00543d592b11d4e0e0c1c88a1b05f90e463f987f52162224c97b961d0c490e0e59f832d1b050bee17f82f916b509260278249010a566c1708a550bde0be455587fe84931eac17d94251cc60cbc0e996731d4e5134124873b03fd0bee3d592b105f60dae17f8b6485f70bec97b88010fea17c485588f8869b181c2c98624853b0a749c04345909e503c01042fd95da2b7c17e8b20867717c4303858d2d510cb62c6887085fb0e7c17e43018aa6586c520887115710bf620584fa84b3096454e4223844635ba17ac0191516187c2df961b026a2ae40868f6a85d721c46ad42e1809e2aba076c04f155e2b245208a6f0dfa0e0c07642d7809e2952162ce57171d))))) (q (q (q (ReplayFast.packedGroup 6 0x543c480570c0e02bc06385f10542104c2c5802500b6071c44983ed0fea03549c481cb02b1031e038802503f6007205ec0bd015102be012800116b217c41fb862911261fd405740a9809a03b405480c701e20fbc375879b10821fd434480d081e301c4000826d004a063c19240c78152013406386eb022a03c2063c001005201c400a8223111502a605480c701da013408585f10002100c09981f4822b13f454e410b881a0652054c04d00e2000401480c701da015c08580a90bfe0454371845500ee1dac16141158bfe100c02b82a10be2105c000861f0f7a1e743cf91430ece1f6c49340a980021d94054410b804a04b2063c195009a00942ca8a41000200a402680ed004a015c597864f0bfe227c18c8b55018e255a076c0ed017200046a28d6f07fa0e74a2a8d9481db000405c810b130203f4a2880ed17a5042e085805717a64f54564410b817203b600086a11add02c62df8f6a809b00040768609009a045405885f10c4e224444988df0fea4714a218765021629ba058c0b1022b000403881151c26224446f8e27031d04560008029002a1e240388025024e0072085c0010132389c54740f18002187c1e494a4809b03b43048001009a03c42f8862711261fd48e286090002510c2f88627112229bc02b841700020a8488981ed02a903c602680b1804a150a026c05701da013407893ff00ae000401485f100e2384c44987f511f202b40f188910c3e1d943de80010052015c15084170bfe1e743cf8767124e091417993d501622e82078c05727fe000401480ed009a17fc0788403004a015c000889f0632301c0638b5481e3009459740ed800202e4078800100e2384c076889281e303c451185f1000214c453840f1804a000404c8981027502e60128b58811f0c24ad9845505850136012966d0002013c02b804d0c12189c448889311be1fd40688e27011e0fbc20191d50246301c3b9839b0e1602e4078810b005212b2085c1e3015a23e419240f187520e6c000804f004a015c38c80f107661d9452c40b9800203447138197009e015c38c80b901e3091c1228417000200a429382a1038e44cc49382cd05d20b2a047c0252cda000402686090c4e224c3fa808f01a3013c0128071013216f2047c04d011e00940428158811f013404780bd010a013c0128114817b4ffc02b408f804a59b400086090c4e224c3fa8085009e015c05e93d502150136012966d0002013c09d80710c0e03c431340378e8e0a5a012c04f011e00dc0128019000202143b1804d151609b454a404d804a00dc047804d0c06100c00c805700022abc2f7830f228629bc063c70b00ed02e618c831314bd0136047841f0c3e1ef47318057004a006405c8417009a1d9ca12868528c2465423888f4809b187c3de8e6307965134150804c811f023c06380cdaace015a063c0251539023e01280b9011e2b1205cc085004a1aca047c05703da009401b808f14aa015c54e8a6f2b2a0c34530408f806e009452a8057153a023c55740379592009601280368163100c02b80010632450c38583132b662d8a04fc409173500de02b80010052054c04f8603002a06ec05895590dc6078c34680bb00aa00da058c057000200a40a9809f002a052c01b409f83a6247a01bc0710c0e015c000802902a618a40f08890804b027c0388001006e538401285ef1a59027e01b802500ae0004014823f067e0c4c02b800100524ffc0128caf08da027a01bc939004b031c20f812900e2055c058886b10c60004a70878f0372181c012805705a634b43318957087a5864448869b0eea034406690b106ee55540a2855b10461b9c01b80b8818f04a40008057018e01c40ab94e12ace347a063c07102ae0004a7080c70296065e18c8d40817301c400080290c3e24dc69689b319e21dbc05c8d308297052c02b40c780e2055c00094e10052005402b81291a8245047038858817300043218197018e02e2094c057000200a40ab840f13ce032c150841700e2181c314889105e6090c0dc878f1bfe42c4aaa855b1046131c301812903ae001c33942178376085a0abc157000201c434b80570376000401481e30176556430186e30d1a351402ac2a1082e44cc1618054842f036438f80558542105c89990ed048a015417182ca82af01c402b805b112242c49168d450297000401480d90c060a8430f84170252027c0eb864901be013407b87bc813f036430182a10376105c094913307da075c238824301be18ea03bc7050dc60a84ad9957480e3000404c802880af013c03b80570002027c04c808500e229e204fc0770aa629fc03b869300ad01de02781570296027c02b80770002080e52081f58eca2aba0abc157000200a402b8e5d0296027c03b917d013200042048789003a049c0c7c7651a5905662048789003a049c19d8d3082af052c1818057025a01da0a5c0570322015c0a5833681e31134449409f809e015c03b809f01e204ee09d8001010a290c55882eb069d03c609d805722fa03c209dc5f10bde2d02078c057000200a404c808500ee1e2402d801d112607ec076c7f507ee02be6f48d94813f015c1818191000204ec54f4057815e2e1c0788057013e02bc0768155009e28aa0aac001009e29343b28a488237000429e8ad08207000417b887d15a103c60fa80af000200a407680991772063c18188911752) (ReplayFast.packedGroup 6 0x94096412f80024d32096c001187904a600092e8824f0004996412380025524631411b8002351c1818cbe82270004a364101800235ea012c025071200543b181010542104ca0593ff12d225cc05d884f04b600940809189034e508a080c025002a1d8c080810b8b5e2342080c0010246042c0808025071200543b181d30376168c4f1942321e227042a2811301760084093959d296a18ac9f6966f1cc6089c95a83ed084a046a093c3bb0f0606ccae1872500d225aa091c10b004a00543b183c510f61f544df410b804a168c085411b84ce309a085c015295a1d8a080c0150ec6009487894230226138c48c831a81bf00049c54025804a095c1c4801101be0e2c06f82a1004a00543b185af04ae058423c8101082e561a06fc0150ec6009412b81610bfa42a40e981d50b5e06ec4e085d32746136428980df0052567495a86c681bf00543b185af04ae05842fe81d32776075484a84d90bc611e49d185031042136c8d782f100c6570c12783bd17d5009600080cd002a1d8c4f182a101b247d449b87052ab21c7caba89790d1a00b401287710eaa0d12066c00128da005a012c369135d0056a10811b002a00942fe85530376074ca1190f12ce63934089955b014a18542f496350a2e57f4326875324321b1a00ac025002a074c085855301be033208dc5030049037e30a84170bfa06ec150825722660fb4008824301be145c429863a8217009400a810b0f56046c20993850856069c9e6411b821600940918507002a07b408d81270f5e350405e8bce824f0c646d9412382161eac0128015082e17f40dd81d31cc6509434287712266047e15095628217009400a84390215046e11185531115042e01285070216009408d80150d8223641f7860f023e065a08dc10b004a005416982231a3e35bc36081d3063e18347138ba91ab646641b988e50292142c1cf87cf0aca158c2c785e6822b0c64091410b821600949cd88d90216005408a8db30236048e1878c8c823708fc1898c2a822b0c64085c1d3002a00946b68d6f284643c407f8113022a319c085830d182104569cd8ba91ab6142c30781b9082e17f42a981bb054244cc6aa85170be60454434850307d623ec6a441158f1e208c2638442821700548fc84170bfa154c0dd95631c9a44cc0528517088500960008d15004a154c081c00108610096962802481e3000461340ed800234f2068c0011911031ead98239077a113c16140bd873a0e82012c015017a00640008025187901de11c9590804b0004301860d0aa601dc6b38025018e0fbcaf291f5273a1eac1bc40c7800234745d382b10c7e47d203bc0010376005420b82a12266180c1f6893723ea1c14aac8077044a085416140bd82a604ba042c0011795005600a80bd2826328405e8085018d03363c48668818f02f400a8303282633ea05ec0150173027c057c00102e5027e0008d14802b00540008ce1013e005600a942302260cbc05790f103a617f430b855303762334b398e4d251e02942f482830cb6145a057c5fd0c2e06ec0e990f128c21ed49dd8e6327c6509204fc303013d02a600091f4813f005404f85d32846180c9998017082a1edc94a819b0855027e0008015053650ac1bd4025800255aa00ac0150002009467040158a0e275c00a409980023382012c303002b00540128099292a168c04f850700020d1c5f8409f8a0e508c08987b71d4e154c87885a32ab605eca4a82fb0f6e168c3019333065e5184a4a82211d4e034c00085532aca1e2479d8f5102920f7c62a4099804a01c4042c7b911fd01c60008d1280b70004a9d40578002366a012c025009f35b41838cb880534da448b4015802a1eac6b78ea7009e5254014404f91fe0136000829a802b005401287b7292a3a9c014c50700022f34671843b185234fc06981da804b141c00b4015802a009400081d32846180c6ce87b9274100960e98d5c802b0054a1180190f72232a00cc0011b61005e0008d68802b000c0e984a30a06352c6ab8445057d000e6f7800180ae07b40148017003201c400a8001009a027a000c017003201c4000800300ae4fe4a7082790d42347a00ac0290002005c0018019002a01c402b93f9004a013c02d8ad304f229dc20183510205016e0008017003201c4a70800300ae00940e382e51641013e0148017003201c4000800300ae4fe4012804f15a609e420183a30235013e012801700020064014807129c2013458d8d410bde07ec8a0404d802e0064000800304f2015a014c0b90be2005c00c80710c0e000402b93f900522eec2cf8baa805302e402b80170002000c00c82790be24fe430f801513461a840af4017805201340668016809b0004027804d00b61fd444986631a09016e042804d0131005e00b8029809a154200bc04d002e01c40008029002a016c9628666802f013400b8085009e01c430380010be20134314889111be02f471380a8809f01c43038001010a17c4026943f015d005e027801706322a0a05ec0710c0e015c05e93d5009a00940c48b8a817b013400086a119f502be67e94871a0d02a6675831919dd0266682948719f50216012804d1629016e68c804d80b602a4304804d013202bc000804f010a1742057c02500b60134027808514750136054805b009a00940008595040502a602d8025009e04ea02dc0a9009a01c405e80010052)) (q (ReplayFast.packedGroup 6 0x106420a841b07c60f8401582f3011648e40ef939f0c56063c0898d27039215240b581330f264e540238041059e41441478f072c9a2f620e4c2f303a604cc0209390826704cc0bc83cd04a21b240e4818d1d31074e002809711ee52c401e8251039218142c3879303fe26ac4da8c3483933dc47b48f3711323d8a089c2f3022615240b5802f0ede01241e481788227115c494859d1ab60c646cf408b80e204740ca800701c253dc92a81b70a0e140c002841500560bcc2d38637022601ec04581c91e9e3b04a5880e71e3107260e48d911b3e1ff45aa41c98f5e0a920dbc1d513223932089c4150225038608e8415083601c428181b701c201c40158507022618cc2d390a905e6022c28389d681c306dc038811d0a06079420a841b0056186c9d586ef0a0e175c08990a901c20bca0dbc071023a140c0f281950832105401d8049036e161428381c9031e093a0e4c0710a0e044a0dbc071023a065401d850303ca106420a802b0c3606f428384e90c6617a42b481130c6e18cc179807b1d8200747518ebd036e0d9c89541b79d624e543ce4195832a01c430d850109a2230a0cac61b068601c42fd84e909a505ae32b80492169057668b81050635047603885070a064d9c01582f3037a07b48c084e91036050c08e945f00e1050e2fc91a082673f3c2528f628257214431c411d81c2044e6a483191af90386267831901172cbc6ad87fd1aa901c603881bd01c21434300895909a2044c08e81330256098413f81ef09b250ac29f808a8267508c038411d80e2050c070411381c206f44ac84d100e25a6402640e180e20644054850500e2180c0c880a9011600ac0df85c500e20bcc0c88129015e513407094512b3a044c0b5810100f605b4768411380560bcc03881910252186c70f816906fe43ec7688faf00f60a6a070c0af005601c40c889e080e301c415f40a18142096206bc107049101c606b811301c201c2089c0d70c364a7c05440d78172035c089811d28a203141fb8de90fe602d41fb81b703da566c14b81cb044e378414e411da8a2035c00b802b02260bcc1fb8de90fee20ac3db96970ebe1764076411381ae0c0410140d783da044a050c30303a500ae72e9477005616bc054944507c6511c05082e301ae049c09982130e0a463c16640d79cba51dc01585af288a0f8c05495a7024d028601585af015d00ae15985070566057417e822d065a021c0d9839b063a511c26180ff005602849cd944507f604740e4861b09de1bbc2c281690bae1aa49d4824f0f56035c59a819528aa17d46b8432da88e057430d8330863b0bf4116944507c2511c0ae81ad281a0cb217ec503056508b61599447273651dc0ae8e5d0c36451c1a182fd07b208b217ec4c300760c72116ce5d288e51141f1815d035a31441648bd481bb147c17e40d786323492050d47702ba0acc9cd944701ba22f406b944507c204740e48e5d066e06b4a0680a1068617840438d1f1822215465c8d49045a3c84792848109de3c8a19bd47702ba0acc9cd944701ba22f406b811d039239740be8553098609dc19b850303660f1c128833b0686008c0208d5510aa0fac7908f291d2245b42778f268677511c0ae861b228d0cdea23815d0c3600ec198d14706850cb604383428567397400b9477022507260ae807f03910a7ea4382be83cf0a7c15941c982ba511c06b83430a2a079c377847728a224cc9178933238e18ac22e41b1a292116401f81b0832b0fcc0e487f51082253418c8194853f521c14f432983b602d40eb4325a09e415c2ae8faa82ff3e8475d817f1edd0c7e2b39634830712e40c1817f031a3e720c1ceb703063a8a18ec3c703650c6e68b81091689088e42c82231ac90c56b25838c852b164414a430d89d2247214ac3ab02120a52184c085060306440a542f59eca3ac4abb957c85cb00e40e7418b9fc23aec0c58f6e82530c0411e40c7818e02bc17240c7860208f400b80af05ea04a4054839b0606026406383290b6d0c0600b83ab0171086610c83da85f713942f4420f8a420bec10742fd891a21fc42342fb9022220415a42f7a00a155c7fd400180022d0a17ac00107a90bce000831c85d7000460642e980025792172c0011acd0b8e000915685c300045cc42d780022942162c00117050b0e0008a7a857f00046c742b580021682159c001163d0ac60008cec853f0004695429b8002348a14bc0011a390a0e0008d3e84f3000455a427580023562136c00119a109a60008da484b700045d342598002354212bc001150d09260008d08848f000467c424380022b0a11fc001147908f60008ac08453000463942278002318a112c00117f508860008bf0843f00045f0421d80022d8210ac0011801080e0008b2a83f7000459d41f580022c4a0f0c0011851076e0008aea83af000460c41d3800233220e5c0011969071e0008dac834f00046b5419b8002338a0cbc001191506560f68303193d063e31590ea8313184420083a5027e251c8a683d32a7905ce3ac84f52b650586760817f1eed028605092ec82bf51944b3415b8bfa432409d404b801e1344025415982b61b7a075c0eb1e0d055e034847c82ab00049bf87ab2816439ca4a8dad000233840a9c0012b5600620a5c00116a5006e7f9801b003905263c98546827704cc00a87630c2600942d788a3022b04541598d6c8267) (q (ReplayFast.packedGroup 6 0x3fbc1318ffa856709fc14d8fea84133c2c13f8f0e83ff03c4189830b02aa005a0fcc50703e71c9c02141f18bfa00549d4876283d71314059410183be04040f8885a83b7369c14e8c22812b02540ff81a9115d025615c81ff033e0acc04a928f03d651ca04ac2b329ce02540ff819f0352068c0228e3d1eda40140ed81f3178a0a9415b8397003907ce2fc874a83b701145df85210a3e40548608fee808b01145b2414793624ea20a2cf730a45027680581db1f4502561598095013a051401f81ff033e06a40d1899d23ce116c2fc82b10c9a097ca39801b24fa57f20a2c03f00d2024a04ec2b3035205140598dd70139051615c82b30dbd027604a82b3033e06a40598397003a03f415b84ef013a156414b8f98813b01a40498023072e00744708f9d1e8e3f3c0fc8f0d028a051c04e81f30cc208d2059c2bb1ff6401412c8fee812b05f40d181a90aa60ae415986df03fe0b34167861304120e6c2fd815f01660aec277809501ce3bfc78680dd1e110b6649382d08167057c3e98f6d200a3fbc787851f04b202cc7fd84772c821394168851b0bd10b3e7088e311c7a037471d42cd807e074a15dc2bb04f20a5c7f542bb9ff209847f642b98a0e07fa15bd0050ab23e7a159c50303fd0ac62fc967e8413056c0ff41b5841206d41838be8841306d460741eb8346067c0ff861703d64a3c015803d00120f840de82b106ba1da4104876f0a2e5802158c1ff27360f1a152c2f71f3d07fe0ff83bb002e0c4c07841f991c259040fc418f831e4a5a0ffc2a501e2046c0ff42a5815e0f1a080c49b02010a8e2478100853b1afc080429b8922040214bc48d020101f603e81008513165c08042838b1e040213fc48b020109ee244810084f3121c0804263890a0402130c483020109662408100847f118c080422b892604020dcc6990371089e25b8258831305f421f40e18bfe08fa02cc05901c1059e10486ae82cb082428e415da79e02ba079c1bb01e504ce30883f882331a0425840c98b3a0402035cd6d03b203246d994bb100e239c08c87ab026601ac9cb4119a976200c3e7914f1b3e05940358da6819336cc68b8d6d074a0e840648da680d7071c30983a50bf604fc0ae806b1b3e18e49e7879f199e162c2d6810112ba2d549128fd9088a3642035c15d1b3e0e9409f84070f56260c6d98b550c2252ec4a3947b031243c4a11811910060f4c1f8870b04560b6407f882f191a33948fd837109c60bb42c5877300d626920aec1c71ce64df45aa87ab1b660fcc4a340c9827e0d840be81d9038e0cbc11383c91ada0fbc0b391d701924df43d589471b6503260be87b3019205747b2425f8ec21e7a00dc01b1391096617985b5227d095e150841307d904ae309812a80f701ec08041f18be607c20e1c1c3061106d618981b4849f1b845fa41b5862e0bfc65b4179836a05e4179424981ea03e406bc1ad01ad08fe3b3926c845b2ea43d78bd28453367c0838b54844f0eac6b64225820e356a104c5fb015d02ae2f18515015600820a1c06909ca050c23e4205820208247fb42038f5601320ffc30b01a101e603c80f083f707ec78d82b91e5907ee15b82bb207507d67d481050fd507be127810083cf1c9c12f804283bf1114080419388da390430081bb0ec6081428684532a7e186426889cf0b1220840c94183ab3e5232080c10103be3522080c10103ce35f2080c10108720c1c660410da456564c92240b389422cdc0598c6e81af060c1794001800208fc12b810d04f1000600080d703e9079e283810083bf040418c830f1afa4eec63641db8aae3ffa0e9c45b2c1211620dcd23704c622c203bc41700ed0556068811b83be4b1408d80af0372055420981ee82ab055417f8098823745f408d415583ce05540f080af03be076c0dc87ab043a07eca6f81d283f7089411084130542444c3f98a1b03ad07be3d5801901da027c042814b057e0fdcaab8a1a83cf439c07841e583da08820efd421004906e602687271d4e010a08dce5d020502560be8f411e8e3d0c7a481a301ba3cda021c095047a071c017811b06b6071c01780af0236009438282eb05c6078caac82a1015a5194acf804327ae55d48c783270f561b8c1fd85eb002e13cc18981da8237034418580f0805f071c0dc83c5078604ec08181df005e5194acf811b0e0a1c7caac82a104f614e4176411b878a0332017c70504360f140f182cd05a20a8c10982870512213c9c8850509de241c08d8315005d077e1e2812c8373071c9f381b883ab026417c80d08373031c057813b0372033438f955903c6084c8c782ed1e8209f44e141b9818a04747834095812a040c038c071010904be02c90bd01c1048e0978122823b128408e8228812b071c04a80192ace02bc30881b901da453440087f501320afc04f82db143603442d1814a812b0254076813f03b2071c05780c702fa059c1e491d7013e07540a596992846003c88541d582fa070c0828920812b07640be87ab03a6075414b82e1015e1bac1e482b102060a0cb55883f10821fd404a82ad0202079c03d837f1d6107563d58017015e027c1f789470031074e3db81c6839336ec1da41b7851a1b7a0cacdb3272e35020c7c64d11d504ce6d98e37179d047605b80b303f5044e0b588b881c31a7c934408b80e204740ca800701c253dc92a81b70a0e140cafe861b0a02) (ReplayFast.packedGroup 6 0x23c45580138e86004a047c1e1043e075c05b87e8806f1c7c282959904720ee4016803680f3141c39380430a0e0064300811f0e3e085c484810280bf04fc10a40519f363e7c1308f98802f504c0124001802e000432881c7062e0c1c0f2401782a20006054800100a2005c187830301a2023c04c4057816a0afa028c05102fa031c1048053015e0f3c03c82f480a345f411e4001800201440544001a2fa02bc0c88135000251440ee80b080a3006420c8e04803302bc04f802f047a015c0f9802f015e00640848051026a514407e8591016101460f38019815e006411280fd018e00bc39380430296000409a80511eca0f3c05f8085053e1c9c02187f30606026409981230e3e00b402f40bf848e09d412d81a72b0218443f990b102661db40e54019802e04eca1180c717925a643d580bf0026027c17483ef084620fc858808526220062112c017013e015c0428295005e08f20eec1dd0479082e8bd81fb0e7908260c882f680a7014c0a541ffa246589a0fdc6d10da6142433e867f0d8d06e60608eb70fbe098c7fc40c181820a8c13d8fea836b0d9400e41a1834208dc9894035806a11420d4c1a904f60a8c83841a99dc6096476d41a584c642120cec4e50ada082a0cbc6370165064e1298c4c829f07bc8f3814e82b316bc1af4155ac961e4c9bc414f829e055413c827f1dcd0556770822b20fd053e777908d04f6421a094cebb1fe2098c7fe411b9d823fdc131900281f7065444540ed9d6e09e475a40df9d72037c75b40bb844a2cba02acf0d1e120a5c7874053820a02e2009c013013200c43938043082e1c7c389403180ee004ea1287ab2cde180c05781bb004a004c3939631008604a487894612846117c05d82f3057e00c407d82c50396066c1f78e75033a20fc07e8193055a09b449885c52962046a018d5590d1a0152009c01301325094b3781bb0e420a84057841304ae00c43aa805308e23964126407181da053c00c8203129201c4134414f8fe6286c15f4071a16252ec03840cf812e033a096c32304f607ea093d3832ae1048e0d3830f032d046e03d80ea822301ec7604103859a141c09140eb819203aa077cef1052e3b6a075c1df1da9037e14b8eb2819f1b7c01940cd9dda3bc413c8ee281833ad412c8eb2814b13b4176409b805e026c1e287b9085d026e017850701362794127409b887200be04d802f038e0c440aa409b83e6026c052802f013207fcaca8018814b0754042409b85f20554017c0cd002e07fc0178319038e0c3c00190bb23f2034402fc2a10eb21c1429c4003800616e402f80cd002e0c640e381ff244200ba02fc0030b72046c03b865103e5000e001805f023601dc001865100be07ca03bc1c70622034202fc00300be18dc217405f8b5e000c1e283bb00be266c21c80de80bf1d8421793c3078a104c2574015802a1d8a019c2b300bd000e03b850700ee16bc0198003009e0b3c1de823928ce056435486a70e3101de054812d0066000c39380c700ee0ef4021407785323ac407580e91e8248d47ec82632b69017e7598eb904c23ad202ec0c5023a4e44747850909de3c2c10482630d9a1d0c3a38f090e42138489f403383fe00cc6088319270e4eec615403386260c5c1858c67277635b2018c7932ae9000e0188003006606d49dd8bd4806700c42d780030066141c1664033927a105c15c403183fe000e0198003018e0172001c0c70aa609440d481a1034a05f47cb8f65005e03bc1b0805100061e0c2b887811fb602a402f826b029e3f843f187e7223a207c9078fc904fa3ee401886748007021c0408273072a049c001827d0e0a26e4165402f802e0c64017405d835206947b281a11f2e03bc019817d01fa01dc00e855d00ba23841ca810280ef16ec28c8251072e3f6c03b8fdf05163ee408886cb1fc901de1308fd922d23f94088911f1f71017601981a9018e3f6a019c087010206a40d081a50b6a16bc0ad80fd00ee18cc31b862f05fa086c067803301ce3d047a7842110a900ce12880a5205a4a241458fcd1ed23e6c7ed8f0b1f7a017407780c1013600ca052c0a51e323c2c7838f0f11c21cd43368f0503723c02052c0c12b3e029411796350bd108be7ed900308420fac6aa40cf8436098418080e7019e3c3c7cf80c12b3e157405288a50039033e0738251205a0a2c0678f011f2a3e4c06282af2c89033e11f855d003a1a940678fe11f9258ac7dc40cf81ce08bc0678f6f2c563d8a067c0ef019d08be7e38fc31e063edc2108733018a0abc11740cf8066231c04d80cf10164bb485e8e7b1e090c0613082511e723cdc7a08f49205a0a2c79f8f3d256642fc46342fd810201dc31786330b5e03f40ad85b5010e068410d899d1e863e640738f090182567c05285e9063e4fc49ad40778a0e06842d782fd059e13d403b42fd8a0e013a17bc1ed2be607b465c81ed05fe36e2175c1df1e110b6e1e1809483ab075428382da82730d2409c42db85b600ac17580fc809f275c02742eb85b607549cd8553059d06d632c81b485c3119c672831118810b6ea2f81d481bf170c00e82ff056d000e06f800283ab07b40ea811b019907560f681d4859f1e2400e822384460c640ca42cd859a0c4c18b830b18c90b36166831106322f5a166c5a5181d0aee0598049119d0ae607e8789003a088c18982b798061dec61742b38566)))) (q (q (ReplayFast.packedGroup 6 0x4c04681fb0dae1aac02b80f30d4e02e40a98199050a0a34145801704a200d400e8f691f9a3f6c1b2851f1a6100d6827906320723e248409083118e42fc85c4013802605ac05c806500d2020c00b81630165004e0b58041012a02e40be817b011200ec07b81af006a004c7c18f811f0a060c14b8f868027154c0098fd901ba3f72009c12b0afa417c831801320c904ae7ef8183120a04aa01ac0b9012a05ec01d81af0112005c01e816b0aa605f401a90f50afa060c0c48191032e054413388c710222204802851f0569054619980dd04de454c40888351f9e054400e419783223fbc7f6871b036a3f2a0c8cf6d1ed60a5c7b3418983123de47bf82971ef906267dd8fc101ba3efa0c1c6ab0073017c0184035812a00ec07b8089007a05ac02080b903063fac01a90391ef6004e28f8bbf00261b7a01ac03b1ed202e40b58041011200e401d8017030624b47f5867b039e3f347fc8f0b04aa147c4638ae9102602d442680348307025404480b9057505ee02680928083034c05c80af0a1a135c2a4906f0082024a0b5c0d3017205ac26b92e082d702e401f809502d612d48a4416b896a51ba0b4cfaf06c60d947d941638b0a1aa40698168814758a445e80a32189056e07780f10a1a02e406983d125a609dc025811282b31004a43831928aa1fcc6d995511a81054e01880570fad05461b283b08147031405182ca827713540bd8459049204ea000c1b90001052eb428000828f4aac0004143832e000209fc1f1000104ee1588000826b089c000413382860002098d3cf000104ae0958000824f05ac000412383a60002089c1130001047ea2f80008217042c000411d82b6000208bc7df000104263ec800082070e1c000406180c2000207bd211000103ce49a800081e3195c00040efa16a0002071d403000103869e1800081b74df400040d9a73e0002069c613000103463178000818f169c00040c18b6a000205fc5b3000102e62d78000816f16b400040b18c2a0002057c5f9000102a63dc8000814b18e4000409f8c6e000204cc63500010216319800080ef18c400040718bfa0002037c5fb000101b60c4820680bf141c000405b91fa016ca828eaa80b706340c38f6080a73f747cb85571fb501362818000808f13bc052404388720002018c6df03f61b5a017c0c11d6e3fe41318fec8017237400292988003002c3938001005d001e003800500720742000c001008500be018800b805e08f4054804700160132023c025008d013600080848017002c01280b902960fdc029804d0f7a10440a581c704060c5c188830702a20ca411081e1043e071415091130fe5002e057804d0f7a027c00580710295011e0a58071017101060cc81268063004c0424025a8c243c4a11860300161e740dd842f085a4894208803103e20092018c1f30099009630a86390a0614fc968819d111e1704ace80f50b11002e005805b0f7202bc01280f280171ee43db81c70322002c3c980310f56054a005c191008e574407187b90f6e071c05787ab0c061e8402d80250082508c87881311bce018c036800b052622ac02f400b8f721edc0c880470c061e8402d80af2ba2508c01280e3026256fc03b876100de002c28484bd0c9603844bf86a9003501de005825c80bf08740f094df0441016eb3980478f721edc0c8804700b600c2023c7b9005e011c38382f30f721edc0e38317060e01dc02f81c280ef06ec0cd81e101b2467412b904b01620cac238405f8f721eac03b8099082603648ce904b05421c2c238947b1caa017c058c9850476008203bc7b901ee0262023c7b90f6e01da020c02504860b5ca6f82c2802f00bc2d78163002e045c28691f128e217e426c84e50af6070401082770a9206aa00bd2c50082005c0178159010e0ef40b18507016202dc2fd8046816f00bc0b185af002e0ef40d880b2808f13942bd895f2a050106017815b002e056404385af077a26f4040861902c6051c2c2943b136213bc26981cd004244dc19083e3276254c200bc02f0b5e058c00b83b728261ae4a4b81b30a0e00eca04815f28e611e403393dd12d60e3c0fb91b525c62f5200bc02f0b5e058c02081b3137a51aca0485fd002e48f2020c02f0b5e058c1dd8095035a141c05885af229207bc27284770a0e056caf486190bf64ea40e680470082092cb42851305b20b32058c6df077a07ec03c40a184560a8c83d408f81de3bb203cc05701b61b5a02ec3bd0129015e36f803783f643aa016c4f509de022a00ccfb10ab2422a009c507005e006400985070e4e010c32882e2803300640a881f88033004c28381d90a0a006401694e9006e02640698efd014202d4aec814a806f004c282850705e601ec02b402d8a0e004c179850500f600b401b8057815a026406983030fd2069a01bc5072bb20062016c0af05e6052c0298e9d03063a3c05a80a08027141c28287270e3e004c01b802d00ae0174ad9804280af141c17980530a0a48fca588eff03c6047201bc50705e6004c02980af0296141403d80971d3a060c02b8e8e80270b4c28381d9002602c40fc82f300f2085c01b8505012e141c057808f048a03c43db84130e3e0bbc1548505012e141c179807b0a5613042e281bf2d0102c6179807903f2085c01b8505012e023c0dd82df2311023e38f82d30a0e02bc282807b03b20bb406587b70a56) (q (ReplayFast.packedGroup 6 0x364468b9349039e1282013c0270ae64cac0bf8070804f1af44708ecd1c7e447c99588891d8a080474f80af0a7614b405884f91dea17a474d8db709ee202c0978ef2802b38fc7f88027002a2224057852d00eb02c417d4015802a15cc995817e804f3fc400a8e3f004e13944ac9149097d009e71f80b109ca22248db84be802b08ac35e807100ea2384132905309de13b47ab82f3223e424c00a90411d02206488e8027110a039415780c51e5d01d611580711c7e034c03a80af0a1a0bea03ad3411e5e13bc0728f5680e30bcc06080b91111018e04280d123b613942f482f3018245e202acd6f20ba2ea2023c6ab00610106033929c807b02bc0688994805b0e14102402b8d4e00c2014cf4504c23d22010c08f0142424414d9076803f400c00f826104fe3b6a00fcef104c641ea008c1a920ee0694776400f80de1e7a000c09f015202ac02f8001015602cc02f8021023a02ac00f84ef09da00a40078011000a01cc034807508f6035c0158041005900ae03890f9026e4cbc06140298042047417980ab02da011c0764021805213bc010402381f2042a010c02909ca01dc011802105e602ac015814b007a042402a900505363ada02ac02900be139403b80ab0056052c2768099004600841eb8069116600240858e1b00aa58d42348041215500f6041846b014500ae7188e3b052e38f2011c02900420bcc02f80ab003e094427784ed005a0abc01580a7015e179428695ad0ec20a240848fcf2012401414d805901be20641eb911d004600f44428fbe805302ac0594021815602cc01080ab00c50086055805f09da13942778461003e026403b8021010e020423e88e1072e265c32a8db52a7217a43c980c90a9a132c2888199034626e40f48395005103260408461004211f4a9c88e12c6a03d401581451fa63352055c0a90cee1d1400f91e7000a4ddc06b80dd0d0e592c3c98113015607b411b83bd027502aeb2580af0e8a055428780ab124e0e02055d11f26ee479c33b964b0a321d14074801f0f261a1c08980ef1b6a0abc05588e10d6e0324775908f04fe420a077cdbf00621ab415780aa81d3592c9bb867701ae037434391e70f26044c3b08289003e0bcc1de81d509a903769bb867702f102ae348802301ae03740be8fcf131e0d8405540dd82f20bcc1de8789003a402c7df8f6b0e9a0ce446440ab9d6e402c0fe8fbe800302ac27480310d5601dc378800105ce052a055c0a90155035611b9158815700c4105801f2a72013a031c06301aa037a031c09f008f037406f402d8132027c6df8db50f2603c401681eb08fa003c72680a2805b027c3c9854d005a04841b790f0805b36fc04f80a2800300b4288801f013e1eac1058dbf2bfa1e4c2a6800100c602ac01d89b8805b007c04f87ab0286082c6df80310caa57f40238517005a054ca68800101570a2c08182c8808f002407c824901ea460c0db81ae808300c404f80412bfa011c05940a78132027c0a440478132027c0aa4041808200c400f804702ae2384149404780ee1bc417384e502e1010637882e7003e01dc1638213008213940a5804705e202aa023c8e1008d010688f8031013e07acb1482ed009d007e36f8041013e007c04ac1eb09de037c074802a803f03bc04a8041013e1bc4b25868705ce029c38480a90dda007a053d1e7000a1fec0b780a72721007e8f3800526ee035c0bc801f0276254c1e3401f803e487a077c099012a07b402080ef013e4ddc06b80f702f21fecb25911f00ee430c0de812309d2150409380a90701049ea79835d01520f1a091c687072644bc1d6870881ef06f427781ff225e0eb46da40ef83da1b7c04f81eb09de4abc02740958082027c179809500f603da04ac0ef012a010404c809f26ee479c004800501ae06f4049810b89de448c89d40f78dbe037a077c2f300821b7c04f80ec812b0bcc02086df013e0254076ceb9200a063406a93771ed9025617980410dbe027c03b809309ca01ec6de80df0296592c9bb91e70a6603bc11b80d6808319dc04f8097012a03b447b806528de002402080f70af21ce4b1a40f78dbe19dc0a1404181da027c33b86df0166025c04a807708c21394010814b037a0fa41f28f59008103b604b80950cee1b7c04f81af281201a405940dd84560a6c08440d5a00a0a8c7f740c98de207ac0a7964b024e1d8404990050aaa3fea049c0ed045609fc7fc408da02640241158ebc8113034c0578804810703241448d968083019426a8092806b02c405780a480270084009808d010e048c22c8dcf0332056a015cf431e8e0a5c7a44021806a004c05c80410042020c015857d035e017c1408047808e013a015c0d301720084041811d011a020400b808701120b6c14090d901aa179428a802b008e10743ae80a2811302e404381af109e07040379122810702e41e2842f1c0206bc04c91228043042c015808701a602242f180830bae02e408e81cd014a15dc28a85e50041028e06290ab00a9008605c811d010e0204010819903460234276801708ee13bc06e8047054e0bbc13e902b014503769f0841d06aa086415581388113020404380d309ca0224010806f09a502260cc80b901a6160c27281c100de15ea041c08d010202e4069850d20de066413b91ef03821ad40994041806a004c04680b9016500d602f801303f6023436b86ab1fd6) (ReplayFast.packedGroup 6 0x14dc071401f80421eac026801f073642ac0628311006214640c983ab18ce46441704031ac960bac63e40278b1605f408385290ebe05742cd401fa156007c010c31118e9007e03d858b0f560c4457f85f703ea064c08387350201006600185c080271eac06c4011815e448c07940058026007c00880051f4e05f404b802100320a040be809704a208142768069296240647eb8fc7204208cc78c402182fa007c0088005004200ec1eb8204804300847d3401f800a3e9c00f801302fa025c14680208027001400982f2803f001403f82f3000a01fc04b828d03f60a2c01d83d72306010402f8011085e3fa47fb90031fae3d3c7e3964500f20c4400f40219fd206047bb401f91ae350200cc081050e025a008c005007e004401a8458802300144879169028d001600280030032001400182f300be004480c8047023500460028011010a0344001858b0d7a008400f8dd50339008614d811680334cac179801182c23e9a002c011004200640028eed212200c484d909104fe42147438027223e02c427684ef2132411484b8f5b0cd61d34138803700ba47bc4d88886806f1a547d3905906da00f474082dd103a20ec42f870d0ef900c6776827f210a3a1c27786b500e23d6c179803708f9001600c80111f4e001401880cd045609ec8444031809200840388031004e447c4708077021e01441158ec71df208c47504051a14241241188f90809337541158e8a806301c44444005803200440108fa70092156402880d323de4cf4b259341000a449c02485590042452401840499df608ac8514031806208ac77c8ec71d4206141074031a142412479a8f91057a083a00cc01100423e9c02d928b009200640c380cd0732051a00cc07b1dd9004602f801908c2004403a805b25160124b3a89ad011e0a2401840758032017c03a809900a200c601880572135026602f815280eb006402f8fa70aae054c028c05301f9006602f8fa700a2060c771818702a6014c07e80570031014e04d82f280a3017c0239084806f04fca3280e51e6100c62ae85551f69008e98988f705c9006e0298d408017025c005828d0036462400d82f30016015c01886530056008c04b81fb050a0a2c14680d529d253dc01b8289064a27ec0b48ca8806f1d8c3b0825f116601d4407401b81aa03f400d800b006e025a011c097001607ec142828d01aa43ac1ca400b8046002c04c80b3013e000c02f8033040a068417980510282024a027c05f009d008e005801d80be07b4027400b8166002c04f842f0772000c0688085004602cc005809f085e0ee43c480b30016027c21783b9000605d404c801d0392014204cc0b3013e034404280030b82002c02f80fd011e10bc070852f07720f943c485e9003a0654273802c812708b45e7408f81c603f2046c9ff1ade11045d4408984522b12005c003001502060cf801280ff0664009405d809a2382025c01300be000c0d6804d0096452404a8047005d012e0268013035a02c404d805f0095014e6a287af1a3d012e057812501b20004002804b005e024c9d59299054a03f2025c04d016213942768047012a02348db87291c79004e026804b08c2004c470839700a6007404d805f0445014e02e83948097017c02580570006026c029404b8006026c02580538b0a006c07e404b8112000c04d814300fe116488f845b135a03f49468003013626b407e82a50d16027403e80b10f1601740d7805300960cd4137827701022ff200cc01921090226058800300de0292043c4a7030501f6026807c8107024c75c900504f63fea03ec0af01820364000955280eb0f8c2144073a84600ec47b918324a9018e04f8ec080b3031c044402980523d0a022cf091e160984787403d8d2a1b0c8b7823480474abc20a830c802b24c4920400d9ece3da41318e9c80171704004c0c1017e00f400680c1017e025c06380af1b7a002400e818f00661ad43c2875700e9002604f8009018e02bc00580232c62559c31e400b8182031c17980bf012e36f400686df019e3ae400a92d500163a8a011c0bf018e030404b8009004624449f34023a5860adc011956705fe170a011c6df00460652004c0bf0182025c004809f229d00261e78008807b01ec01e400d813e003201ec07d14c1008e14e8eb8801b14ec057879c8017076c0a08044801301b4758400580163aec0028ffd04fe4042002c00b025200140058ebb001a4ca488f8119039e04b416884a118e90016002817d0269001641b86811c7e312c0048005026a44fc0bf818b007a031c0bb823706fa13a4897400da6523c42005c00b0306003475d4015810a01cc031807502fa008a006c29b2021002e00a800d1c7e13942778083001625649a0913f1e6603947ae400b9c7e009c88f84ef09da2384444800b040201dc02c408380be0034023907880b3411c7ae909d20b6427c7c78059217e36da00ac00d1c7e3b64777868108ae116c05780052b1a2372006ce3f002a3b640068ef5004f449c05884e50a8100360138ee70d7a38fc006901b09d64934754911f1d8a139403888e11112080405791b704be3a7c144823080e3139492689592292035a006c74d0d7a38fc88f8ec500e2146405795ad0402003474f8077816213948db4071a23e3b140138ee70d7a38fc9a084592292115c74a80051d3e19242908339001a017c128829d0402))) (q (ReplayFast.packedGroup 5 0x3475e872f005d002603780130001001600087ab01b600043d5800b015e009400280d90082566400440058016010c08f8053000a0c1c5c34005860e33340028b0c801700043d580fd009e453c010800f02621c1c3b38471097600ac0238011002e002c18980bd006a00f2023c02100020c6439783171ade05346088035ab66006a00fc05f003d006e02f801a805f017c044402b80be024a013c05f0055008e02f806a8043017c08a401d80be015a00bc05f1b65004602f8d6c8017017c68b4007816217a2002c04301520c1c674800525020c5c3f98bf521625664a5d8ca8800b04140838ca1004e3352000c06f009a017c0038011215602b4002800b1b2200041838ccc80034e2400090dc8023001404d80070021002e002809b000e002c05a801181520bcc78c804d11660442005c007000a017c5aa80a9023e2d6456f94df27122c32002c05f0016005c00882f3004600143fa890b1436356c0108cfa800b017c00e800700220bcc00b80231ada2ea44718801060e32e46b7805529765554a00895b1c6e03f468f813d0e16032c3b9804d000a000423480612b2e01ec3908165017601b41e782f480470c0ca4387f51082017c2598313063200f46728d4102e6045200bc05f002d004602f8011002f364418c8d54802302c402f804d00060294003801d002202d400b8ba91ada012c09e8d6f011a555440087f514364a0467d80ff00fa1e9c12083eb005e057c7844017a90e1fcc8588023002e03f402f83190626275c5e7803d08020ef4086402380be0c640ac8bce8023017c005c00716aa0c645974007809a00d4179802300220124003809100ca42a40028001006a008c003809100ca001404f80b100be00d40118007012201a40398763051206ec0058047023246dc5e784e729b1012601a82f3004600443b1828900f63adc01a82f300f6018a008c05f006a06ec063895900b2004427280570105008e02f80350092013424f802300a20c141eb809100ca161402b80b280a30134011849f005f00bc043809480470124026849f0376027c01f80050046046a024c051009a00d41798763003201ec144804700922efa028c05f0ec600d4026801905060bcc24f807b008e01445dc80eb060a0f5c0054051806a0bcc03d804980e63ada023c07b03b2050475b80d51f39004600880608083017c07d403f810a15b201ec05f185500ee04087f0806f017c36f403581360472018c06f05a9009e054914e8043453caa9804d0001007e37880c50f5642ac00f8d9116aa32342fb8e7d0ff21fdc433886d0162008405b80bf1b4e367c28580268043364426e84df03be131c08a8d9f05ce) (q (ReplayFast.packedGroup 3 0x86c01f80330012021410d80b70022003427380070a26000c04b800b00021eac383820d140a11c41088291077e013a008c00305e600041b790f1003d0036004821b007e002c00280b72c96000c00087ab0dfe1c1c098800d02ce00c400a84d109d2508c976804501ce00a2006c0010f5604c4004821b007e022c05b8003012e002c002964b05e65134108800d0502019c1608090801b00043d586bb05221e0c1df801b005600b4011400b800a002405b964b000600043d58183003a00e401b80270d5a07ec6e1865502621dc4108800b00760b04989918308d1002e00480b700060bcc03d800500021eac147922506a6) (ReplayFast.packedGroup 0 0x134002800100320022000c00300021eac00740038016001400480b72c96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35855 : (runProg 6 (evenMask 217) (s35855,get4 s35855 0) p35855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h80 h94 h102 h103 h104 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35855 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R (R Z7459 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z883,(R (R Z4663 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6114,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z175,Z3729,Z7778,Z175⟩,⟨Z1023,(R Z4978 u127 127),Z1023,Z1023⟩,⟨Z1820,Z5495,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6582,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,(R (R Z4112 u60 60) u124 124),Z466,Z466⟩,⟨(R u24 Z1208 24),(R Z5101 u127 127),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2029 103),(R (R Z5614 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u126 Z2771 126),(R (R Z6917 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z568,(R Z4366 u127 127),Z568,Z568⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨Z2237,(R Z5797 u102 102),Z2237,Z2237⟩,⟨Z3041,Z7238,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7485 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z930,(R Z4718 u127 127),Z930,Z930⟩,⟨(R u24 Z1624 24),Z5404,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2447,Z6238,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7841,(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5014,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R Z5518 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z6763,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z498,(R Z4156 u102 102),Z498,Z498⟩,⟨(R u93 Z1281 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R Z5662 u127 127),Z2152,Z2152⟩,⟨(R u103 Z2829 103),Z6961,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z600,Z4426,Z600,Z600⟩,⟨Z1416,(R Z5259 u102 102),Z1416,Z1416⟩,⟨(R Z2265 u60 60),(R (R (R Z5851 u60 60) u124 124) u127 127),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R Z7302 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7547,(R u65 Z66 65)⟩,⟨Z971,(R (R Z4918 u60 60) u124 124),Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3821,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1127,(R (R Z5048 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u104 Z1863 104),(R (R Z5548 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2649 u60 60),(R (R Z6792 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z519,Z4238,Z519,Z519⟩,⟨Z1333,(R (R Z5164 u102 102) u127 127),Z1333,Z1333⟩,⟨Z2179,(R (R Z5702 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u104 Z2874 104),(R (R Z7071 u16 16) u80 80),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4520 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,(R Z5297 u127 127),Z1451,Z1451⟩,⟨(R Z2292 u124 124),Z5978,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3318,(R (R Z7405 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,Z7690,(R u1 Z104 1)⟩,⟨Z997,(R (R Z4949 u60 60) u124 124),Z997,Z997⟩,⟨Z1765,Z5458,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6422,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3881,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,(R Z5072 u127 127),Z1187,Z1187⟩,⟨Z1949,(R (R Z5578 u60 60) u124 124),Z1949,Z1949⟩,⟨(R Z2680 u124 124),Z6851,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z547,(R (R Z4302 u60 60) u124 124),Z547,Z547⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨Z2211,Z5739,Z2211,Z2211⟩,⟨(R (R Z2968 u60 60) u62 62),Z7187,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4579 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5322,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,(R (R Z7439 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z7470 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z905,(R (R Z4684 u60 60) u124 124),Z905,Z905⟩,⟨(R u29 Z1566 29),Z5366,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z6142,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z182,Z3737,Z7786,Z182⟩,⟨Z1030,Z4987,Z1030,Z1030⟩,⟨Z1827,(R (R Z5500 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2555 113),Z6654,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,Z4123,Z475,Z475⟩,⟨(R u24 Z1212 24),Z5109,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),Z5633,(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,⟨(R Z2783 u102 102),(R (R Z6936 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z575,Z4380,Z575,Z575⟩,⟨Z1402,(R Z5234 u127 127),Z1402,Z1402⟩,⟨Z2241,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),Z7258,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7490,(R u1 Z39 1)⟩,⟨Z934,(R (R (R Z4728 u60 60) u124 124) u127 127),Z934,Z934⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5411 u127 127),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z6294 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R Z5023 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1851 104),(R (R Z5529 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2603 113),Z6774,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,(R (R Z4178 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1293 93),Z5142,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z5671 u127 127),Z2159,Z2159⟩,⟨Z2841,Z6994,Z2841,Z2841⟩⟩,⟨⟨Z611,(R (R Z4458 u60 60) u124 124),Z611,Z611⟩,⟨Z1424,(R (R Z5265 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2270,(R Z5859 u127 127),Z2270,Z2270⟩,⟨Z3237,Z7323,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7556,(R u65 Z70 65)⟩,⟨Z984,Z4924,Z984,Z984⟩,⟨Z1730,Z5436,Z1730,Z1730⟩,⟨(R u113 Z2506 113),(R (R Z6347 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3830,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z5055 u60 60) u124 124) u127 127),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 Z1879 45),(R Z5554 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2653 u60 60),Z6809,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z531,(R Z4250 u127 127),Z531,Z531⟩,⟨Z1341,(R Z5177 u127 127),Z1341,Z1341⟩,⟨Z2184,(R (R Z5714 u60 60) u124 124),Z2184,Z2184⟩,⟨(R Z2888 u88 88),(R (R Z7076 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z694 u16 16),Z4540,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1462 u124 124),Z5303,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2298 45),Z6002,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R (R Z7412 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,Z7714,(R u65 Z118 65)⟩,⟨(R u24 Z1001 24),(R Z4957 u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1788 u39 39),(R Z5463 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3886,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1195 u88 88),Z5081,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨Z1374,Z5208,Z1374,Z1374⟩,⟨Z2218,(R (R Z5744 u60 60) u124 124),Z2218,Z2218⟩,⟨(R u126 Z2979 126),(R (R Z7193 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4595 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),Z5329,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6062,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3430,(R (R Z7443 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R (R Z7474 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z920,(R (R Z4698 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1580 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3758,Z7822,(R Z189 u72 72)⟩,⟨(R Z1037 u88 88),Z4996,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1834,Z1834⟩,⟨Z2575,Z6721,Z2575,Z2575⟩⟩,⟨⟨Z483,Z4130,Z483,Z483⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5117,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u109 Z2116 109),(R Z5642 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2805,(R (R Z6941 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z585,(R Z4388 u102 102),Z585,Z585⟩,⟨Z1408,(R (R Z5244 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2246,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2246,Z2246⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7282,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,Z7500,(R u1 Z43 1)⟩,⟨Z958,Z4908,Z958,Z958⟩,⟨Z1659,Z5418,Z1659,Z1659⟩,⟨(R u104 Z2469 104),(R (R Z6310 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u8 Z260 8),Z3800,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u24 Z1096 24),(R (R Z5028 u102 102) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1855 104),Z5535,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2613 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,(R Z4188 u127 127),Z506,Z506⟩,⟨Z1310,(R Z5147 u127 127),Z1310,Z1310⟩,⟨Z2166,(R (R Z5690 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u24 Z2853 24),Z7021,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z615,Z4487,Z615,Z615⟩,⟨(R Z1437 u60 60),(R Z5276 u127 127),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2277,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2277,Z2277⟩,⟨Z3274,Z7369,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7612,(R u1 Z90 1)⟩,⟨Z989,Z4932,Z989,Z989⟩,⟨Z1737,Z5443,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3847,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5061,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5567,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2667,Z6832,Z2667,Z2667⟩⟩,⟨⟨Z537,Z4256,Z537,Z537⟩,⟨Z1348,Z5183,Z1348,Z1348⟩,⟨Z2188,(R Z5720 u102 102),Z2188,Z2188⟩,⟨(R u113 Z2921 113),Z7093,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4544 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5309 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6018,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R (R Z7417 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,Z7740,(R u65 Z128 65)⟩,⟨Z1005,(R Z4965 u127 127),Z1005,Z1005⟩,⟨(R u103 Z1798 103),(R Z5475 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2527 49),Z6542,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1199 u88 88),Z5088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5595 u60 60) u124 124),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2734,Z6873,Z2734,Z2734⟩⟩,⟨⟨Z559,(R Z4334 u102 102),Z559,Z559⟩,⟨Z1383,Z5212,Z1383,Z1383⟩,⟨Z2223,(R Z5754 u102 102),Z2223,Z2223⟩,⟨(R Z2996 u124 124),(R (R Z7198 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5335,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6082,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3439,(R (R Z7448 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R (R Z7478 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z924,(R Z4707 u127 127),Z924,Z924⟩,⟨(R u93 Z1591 93),(R Z5385 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6210,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3762,Z7831,(R Z193 u72 72)⟩,⟨(R Z1041 u88 88),Z5006,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1843 u40 40),Z5514,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2579 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5127,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2136,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2136,Z2136⟩,⟨Z2817,(R (R Z6945 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z593,(R (R Z4409 u60 60) u124 124),Z593,Z593⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨Z2253,(R Z5842 u127 127),Z2253,Z2253⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7532,(R u65 Z62 65)⟩,⟨Z967,(R Z4912 u102 102),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5424,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z6321 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨(R u24 Z1108 24),(R (R Z5039 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1859,(R (R Z5539 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,(R Z4219 u102 102),Z510,Z510⟩,⟨Z1327,(R Z5159 u102 102),Z1327,Z1327⟩,⟨Z2175,(R Z5697 u127 127),Z2175,Z2175⟩,⟨Z2868,(R (R Z7053 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4504 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1444,Z1444⟩,⟨Z2286,Z5962,Z2286,Z2286⟩,⟨(R u126 Z3306 126),(R (R Z7400 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z7617,(R u1 Z100 1)⟩,⟨Z993,(R Z4943 u102 102),Z993,Z993⟩,⟨(R Z1760 u102 102),(R Z5453 u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2514 113),Z6398,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1155 24),Z5066,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1945 u40 40),Z5573,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2676 u124 124),Z6843,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z543,(R Z4278 u102 102),Z543,Z543⟩,⟨(R Z1355 u94 94),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2199,Z5733,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7154,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R u29 Z1475 29),Z5317,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7434 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3722,Z7754,(R u8 Z158 8)⟩,⟨Z1009,Z4973,Z1009,Z1009⟩,⟨(R u103 Z1809 103),Z5488,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),Z6562,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4087 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5093 u102 102),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2016 103),Z5603,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2757,Z6882,Z2757,Z2757⟩⟩,⟨⟨Z563,Z4356,Z563,Z563⟩,⟨Z1390,(R Z5221 u127 127),Z1390,Z1390⟩,⟨Z2230,(R (R Z5776 u60 60) u124 124),Z2230,Z2230⟩,⟨Z3016,Z7205,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4651,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5342,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6098,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R (R Z7454 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R (R Z7460 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z894,(R (R Z4664 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1557 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6118,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z176,Z3732,Z7780,Z176⟩,⟨Z1024,Z4980,Z1024,Z1024⟩,⟨Z1821,(R (R Z5496 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6586,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z469,(R Z4119 u127 127),Z469,Z469⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5104,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5621 u102 102),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2773,(R (R Z6932 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z569,(R Z4368 u127 127),Z569,Z569⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨Z2238,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2238,Z2238⟩,⟨Z3045,Z7239,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R (R Z7486 u16 16) u80 80),Z35⟩,⟨Z931,(R Z4720 u127 127),Z931,Z931⟩,⟨(R Z1629 u16 16),(R (R Z5405 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2456 u40 40),Z6242,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7842,(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5017,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z4163,Z499,Z499⟩,⟨(R u93 Z1286 93),(R Z5137 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨(R u103 Z2832 103),Z6962,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z605,Z4428,Z605,Z605⟩,⟨Z1418,Z5261,Z1418,Z1418⟩,⟨(R Z2266 u60 60),Z5853,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3216,(R (R Z7304 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,Z7548,(R u65 Z67 65)⟩,⟨Z979,(R Z4920 u127 127),Z979,Z979⟩,⟨Z1712,(R Z5430 u127 127),Z1712,Z1712⟩,⟨(R u49 Z2500 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3823,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1128,(R Z5050 u127 127),Z1128,Z1128⟩,⟨Z1864,(R Z5550 u127 127),Z1864,Z1864⟩,⟨(R Z2650 u60 60),Z6799,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z522,(R (R Z4242 u60 60) u124 124),Z522,Z522⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨Z2180,(R Z5704 u127 127),Z2180,Z2180⟩,⟨(R u104 Z2878 104),(R (R Z7072 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z671,Z4527,Z671,Z671⟩,⟨Z1453,Z5299,Z1453,Z1453⟩,⟨(R Z2293 u124 124),Z5986,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R (R Z7406 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7698,(R u65 Z115 65)⟩,⟨Z998,(R Z4951 u127 127),Z998,Z998⟩,⟨Z1774,Z5459,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3882,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1191,Z5073,Z1191,Z1191⟩,⟨(R Z1950 u40 40),(R Z5580 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2681,Z6855,Z2681,Z2681⟩⟩,⟨⟨Z548,(R (R Z4304 u60 60) u124 124),Z548,Z548⟩,⟨Z1368,Z5204,Z1368,Z1368⟩,⟨Z2212,(R (R Z5740 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2970 u60 60),(R (R Z7189 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z750,(R (R Z4580 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1490 93),Z5323,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3424,(R (R Z7440 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z7471 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z906,(R Z4692 u127 127),Z906,Z906⟩,⟨(R u29 Z1567 29),Z5367,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z183,Z3738,Z7796,Z183⟩,⟨Z1031,(R (R Z4988 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1828,(R Z5502 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6670,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z477,Z4124,Z477,Z477⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5111,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2084 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,(R (R Z6937 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z579,Z4382,Z579,Z579⟩,⟨Z1404,Z5236,Z1404,Z1404⟩,⟨Z2242,(R (R Z5806 u102 102) u127 127),Z2242,Z2242⟩,⟨(R Z3049 u124 124),Z7264,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7494,(R u1 Z40 1)⟩,⟨Z936,Z4904,Z936,Z936⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5412 u60 60) u124 124),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z6298 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z244,Z3795,Z244,Z244⟩,⟨(R u93 Z1088 93),(R Z5024 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,(R Z5531 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z6778,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,(R (R Z4179 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1299 93),Z5143,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,(R Z5675 u102 102),Z2161,Z2161⟩,⟨(R u24 Z2844 24),Z7000,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4459 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1425,(R Z5267 u127 127),Z1425,Z1425⟩,⟨Z2272,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2272,Z2272⟩,⟨Z3264,Z7325,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7581,(R u65 Z71 65)⟩,⟨Z985,Z4926,Z985,Z985⟩,⟨Z1731,Z5439,Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3833,Z300,Z300⟩,⟨(R (R Z1143 u88 88) u94 94),Z5058,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z1880 45),(R Z5555 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2654 u60 60),Z6811,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z534,(R Z4251 u127 127),Z534,Z534⟩,⟨Z1342,Z5179,Z1342,Z1342⟩,⟨Z2185,(R Z5716 u127 127),Z2185,Z2185⟩,⟨Z2893,(R (R Z7078 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4541 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5304 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2299 45),Z6006,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R (R Z7413 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,Z7716,(R u65 Z125 65)⟩,⟨(R u24 Z1002 24),Z4960,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1789,Z5469,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6533,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z3962 u60 60) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1196 u88 88),Z5083,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5587,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2713 113),Z6867,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,Z4319,Z556,Z556⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨Z2219,(R Z5746 u127 127),Z2219,Z2219⟩,⟨(R u126 Z2989 126),(R (R Z7195 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4596 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),Z5330,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨Z3433,(R (R Z7444 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R (R Z7475 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z921,(R (R Z4699 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1581 93),(R Z5372 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6182,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3759,Z7823,(R Z190 u72 72)⟩,⟨(R Z1038 u88 88),Z4997,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6724,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5122,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 Z2121 109),Z5643,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2809,(R (R Z6942 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨(R Z588 u16 16),Z4402,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(R Z5246 u127 127),Z1409,Z1409⟩,⟨Z2247,(R (R Z5813 u102 102) u127 127),Z2247,Z2247⟩,⟨(R u126 Z3195 126),(R (R Z7293 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,Z7515,(R u1 Z44 1)⟩,⟨Z959,Z4909,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2472 104),(R (R Z6311 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u8 Z261 8),Z3810,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1099 24),Z5036,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u104 Z1856 104),Z5536,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2614 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z4202,Z507,Z507⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨Z2170,Z5693,Z2170,Z2170⟩,⟨(R u24 Z2855 24),Z7022,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4501 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1440,(R Z5278 u102 102),Z1440,Z1440⟩,⟨Z2279,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2279,Z2279⟩,⟨Z3284,Z7381,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7613,(R u1 Z91 1)⟩,⟨(R u24 Z990 24),Z4933,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3854,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨Z1930,Z5568,Z1930,Z1930⟩,⟨Z2670,Z6839,Z2670,Z2670⟩⟩,⟨⟨Z539,Z4258,Z539,Z539⟩,⟨Z1349,(R (R Z5184 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2189,(R Z5721 u102 102),Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7100,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4550 u127 127),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1469 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2312 45),Z6022,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,(R (R Z7419 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7748,(R u65 Z129 65)⟩,⟨(R u24 Z1006 24),Z4966,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1799,(R Z5476 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6546,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,Z5089,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5597 u127 127),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2750,Z6874,Z2750,Z2750⟩⟩,⟨⟨Z560,(R Z4336 u102 102),Z560,Z560⟩,⟨Z1386,(R Z5213 u102 102),Z1386,Z1386⟩,⟨Z2224,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2224,Z2224⟩,⟨Z2999,(R (R Z7199 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5336,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7450 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3501,(R (R Z7481 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4710 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6218,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3763,Z7832,Z194⟩,⟨Z1042,Z5007,Z1042,Z1042⟩,⟨(R Z1844 u40 40),Z5515,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2586 49),Z6743,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z492,Z4143,Z492,Z492⟩,⟨(R u24 Z1223 24),(R Z5129 u102 102),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2145,Z5657,Z2145,Z2145⟩,⟨(R u103 Z2819 103),Z6950,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z594,(R (R Z4410 u60 60) u124 124),Z594,Z594⟩,⟨Z1413,(R (R Z5255 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2255,(R (R Z5844 u60 60) u124 124),Z2255,Z2255⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z7534,(R u65 Z63 65)⟩,⟨Z968,Z4915,Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5425,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3817,Z281,Z281⟩,⟨(R u24 Z1111 24),Z5043,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1860,(R Z5541 u127 127),Z1860,Z1860⟩,⟨Z2626,(R (R Z6788 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z511,(R Z4220 u102 102),Z511,Z511⟩,⟨Z1328,(R Z5160 u102 102),Z1328,Z1328⟩,⟨Z2176,Z5698,Z2176,Z2176⟩,⟨(R u104 Z2869 104),Z7066,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4511 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,(R (R Z5284 u102 102) u127 127),Z1445,Z1445⟩,⟨(R Z2289 u124 124),Z5966,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3310,(R (R Z7401 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,Z7618,(R u1 Z101 1)⟩,⟨(R u24 Z994 24),Z4945,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1761 u102 102),Z5454,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨(R u24 Z1158 24),Z5067,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1946 u40 40),(R (R Z5574 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2677,Z6847,Z2677,Z2677⟩⟩,⟨⟨Z544,(R Z4280 u102 102),Z544,Z544⟩,⟨(R Z1356 u94 94),Z5193,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2205,(R (R Z5735 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u113 Z2939 113),Z7157,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4568,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5318 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z6038,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R Z7435 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3724,Z7758,(R u8 Z159 8)⟩,⟨Z1017,Z4974,Z1017,Z1017⟩,⟨(R u103 Z1810 103),Z5490,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2532 49),Z6566,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4095,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1205 24),Z5096,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2019 103),(R (R Z5605 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u126 Z2762 126),Z6883,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z564,(R (R Z4358 u60 60) u124 124),Z564,Z564⟩,⟨Z1391,Z5222,Z1391,Z1391⟩,⟨Z2232,(R (R Z5780 u60 60) u124 124),Z2232,Z2232⟩,⟨Z3018,Z7206,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6102,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3456,(R (R Z7455 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R (R Z7468 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z903,(R Z4672 u127 127),Z903,Z903⟩,⟨(R u29 Z1564 29),(R Z5362 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6130,Z2382,Z2382⟩⟩,⟨⟨Z177,Z3733,Z7781,Z177⟩,⟨Z1025,Z4981,Z1025,Z1025⟩,⟨Z1822,(R Z5498 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,(R Z4120 u127 127),Z471,Z471⟩,⟨(R u24 Z1210 24),(R Z5106 u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u126 Z2775 126),(R (R Z6933 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z573,Z4370,Z573,Z573⟩,⟨Z1396,Z5231,Z1396,Z1396⟩,⟨Z2239,(R (R Z5801 u102 102) u127 127),Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),Z7241,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R (R Z7487 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z932,(R (R (R Z4726 u60 60) u124 124) u127 127),Z932,Z932⟩,⟨Z1639,Z5408,Z1639,Z1639⟩,⟨(R (R Z2457 u16 16) u40 40),Z6254,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1849 104),Z5526,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2591 49),Z6766,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z4164,Z500,Z500⟩,⟨(R u93 Z1287 93),(R Z5139 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z5668,Z2157,Z2157⟩,⟨(R Z2835 u127 127),Z6964,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z606,(R Z4435 u102 102),Z606,Z606⟩,⟨Z1419,Z5262,Z1419,Z1419⟩,⟨(R Z2267 u60 60),(R (R Z5854 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3234,(R (R Z7305 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7551,(R u65 Z68 65)⟩,⟨Z980,Z4922,Z980,Z980⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u49 Z2502 49),(R (R Z6345 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3824,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1131,(R (R Z5051 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1868,(R Z5552 u102 102),Z1868,Z1868⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨Z525,(R (R Z4243 u60 60) u124 124),Z525,Z525⟩,⟨Z1336,Z5174,Z1336,Z1336⟩,⟨Z2182,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2182,Z2182⟩,⟨(R u104 Z2880 104),(R (R Z7073 u16 16) u80 80),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z692 u16 16),Z4534,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1456,(R (R Z5300 u60 60) u124 124),Z1456,Z1456⟩,⟨(R Z2294 u124 124),Z5990,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3320,(R (R Z7409 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,Z7699,(R u65 Z116 65)⟩,⟨Z999,Z4952,Z999,Z999⟩,⟨(R Z1786 u39 39),Z5460,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),Z6430,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3883,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1192,Z5075,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5581 u60 60) u124 124),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z551,Z4314,Z551,Z551⟩,⟨Z1369,(R (R Z5205 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2215,(R Z5742 u127 127),Z2215,Z2215⟩,⟨(R Z2971 u62 62),(R (R Z7191 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z767,(R Z4587 u127 127),Z767,Z767⟩,⟨(R u93 Z1491 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R (R Z7441 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z7472 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z907,Z4694,Z907,Z907⟩,⟨(R u29 Z1568 29),Z5368,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6150,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z187,Z3741,Z7818,Z187⟩,⟨Z1035,(R Z4990 u127 127),Z1035,Z1035⟩,⟨Z1832,(R (R Z5503 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6674,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,Z4126,Z478,Z478⟩,⟨(R u24 Z1214 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2110 109),Z5639,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2789,(R (R Z6939 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z580,Z4384,Z580,Z580⟩,⟨Z1406,Z5237,Z1406,Z1406⟩,⟨Z2243,(R Z5807 u102 102),Z2243,Z2243⟩,⟨(R (R Z3050 u124 124) u127 127),Z7277,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7495,(R u1 Z41 1)⟩,⟨Z941,Z4905,Z941,Z941⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z5414 u127 127),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z6306 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z247,Z3797,Z247,Z247⟩,⟨Z1091,(R Z5025 u102 102),Z1091,Z1091⟩,⟨Z1853,Z5532,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,(R (R Z4180 u60 60) u124 124),Z504,Z504⟩,⟨Z1304,Z5144,Z1304,Z1304⟩,⟨Z2164,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2164,Z2164⟩,⟨(R u24 Z2847 24),Z7004,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4460 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1427,(R Z5268 u102 102),Z1427,Z1427⟩,⟨Z2273,(R (R Z5863 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3272,Z7331,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z7582,Z87⟩,⟨Z986,(R Z4928 u102 102),Z986,Z986⟩,⟨Z1735,(R (R Z5440 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3843,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5059,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1894 u39 39),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2661,Z6813,Z2661,Z2661⟩⟩,⟨⟨Z535,(R Z4252 u127 127),Z535,Z535⟩,⟨Z1343,(R (R Z5180 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2186,(R Z5718 u102 102),Z2186,Z2186⟩,⟨(R u49 Z2895 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,(R (R Z4542 u60 60) u124 124),Z715,Z715⟩,⟨(R Z1464 u124 124),(R Z5306 u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2302 45),Z6010,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3330,(R (R Z7414 u16 16) u80 80),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z7734,(R u65 Z126 65)⟩,⟨Z1003,Z4962,Z1003,Z1003⟩,⟨(R Z1791 u39 39),(R (R Z5470 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2525 49),Z6534,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4051,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1197 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5593,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2714 113),Z6868,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨Z1380,Z5210,Z1380,Z1380⟩,⟨Z2220,(R (R Z5747 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u126 Z2990 126),(R (R Z7196 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4603 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5333,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2330 45),Z6074,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z7446 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R (R Z7476 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z922,(R (R Z4700 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1582 93),Z5376,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6190,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z191,Z3760,Z7826,Z191⟩,⟨Z1039,(R (R Z4999 u60 60) u124 124),Z1039,Z1039⟩,⟨(R Z1839 u40 40),Z5511,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2577 49),Z6726,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,⟨(R u24 Z1219 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2122 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),(R (R Z6943 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z590 u16 16),Z4406,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1410,(R Z5249 u102 102),Z1410,Z1410⟩,⟨Z2249,(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),Z2249,Z2249⟩,⟨(R u126 Z3196 126),(R (R Z7294 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7516,(R u1 Z45 1)⟩,⟨Z960,Z4910,Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5421,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2475 104),(R (R Z6313 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u8 Z262 8),Z3811,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 Z1106 24),Z5037,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1857 104),Z5537,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2615 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,Z4210,Z508,Z508⟩,⟨Z1322,(R (R Z5154 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2171,Z5694,Z2171,Z2171⟩,⟨(R u24 Z2858 24),Z7026,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4502 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1441,(R Z5279 u102 102),Z1441,Z1441⟩,⟨Z2281,Z5954,Z2281,Z2281⟩,⟨(R u126 Z3304 126),Z7382,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7614,(R u1 Z92 1)⟩,⟨Z991,(R (R Z4934 u60 60) u124 124),Z991,Z991⟩,⟨Z1758,Z5449,Z1758,Z1758⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨(R u24 Z1149 24),Z5063,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1931,(R (R Z5569 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2673,Z6841,Z2673,Z2673⟩⟩,⟨⟨Z541,Z4272,Z541,Z541⟩,⟨Z1353,(R (R Z5187 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2197,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z7121,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4552 u127 127),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u29 Z1471 29),Z5313,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6026,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7421 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7750,(R u65 Z130 65)⟩,⟨(R u24 Z1007 24),(R Z4970 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1800,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1202 24),Z5090,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5599 u102 102),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2755 u62 62),Z6875,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z561,Z4350,Z561,Z561⟩,⟨Z1388,Z5218,Z1388,Z1388⟩,⟨Z2225,Z5768,Z2225,Z2225⟩,⟨Z3011,(R (R Z7200 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4619 u102 102) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6090,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,(R (R Z7451 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,(R (R Z7482 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z927,(R (R Z4711 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1604 u127 127),(R (R Z5389 u102 102) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6226,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,Z7833,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R (R Z5009 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1845 104),Z5516,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2587 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z496,Z4146,Z496,Z496⟩,⟨Z1254,Z5132,Z1254,Z1254⟩,⟨Z2150,Z5658,Z2150,Z2150⟩,⟨Z2820,Z6952,Z2820,Z2820⟩⟩,⟨⟨Z595,(R (R Z4412 u60 60) u124 124),Z595,Z595⟩,⟨Z1414,(R Z5257 u127 127),Z1414,Z1414⟩,⟨Z2257,(R Z5846 u127 127),Z2257,Z2257⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7538,(R u65 Z64 65)⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1114,(R (R Z5044 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u104 Z1861 104),(R Z5542 u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2628,(R (R Z6789 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z512,Z4227,Z512,Z512⟩,⟨Z1329,(R Z5161 u102 102),Z1329,Z1329⟩,⟨Z2177,(R (R Z5699 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2871,(R (R Z7068 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4516,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,Z5294,Z1447,Z1447⟩,⟨Z2290,(R (R Z5970 u16 16) u80 80),Z2290,Z2290⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7402 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,Z7622,(R u1 Z102 1)⟩,⟨(R u24 Z995 24),Z4947,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1762,(R Z5455 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3875,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨(R Z1947 u40 40),(R Z5576 u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2678 u124 124),Z6849,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z545,Z4296,Z545,Z545⟩,⟨(R Z1358 u94 94),Z5194,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2209,(R Z5737 u127 127),Z2209,Z2209⟩,⟨(R Z2942 u125 125),Z7158,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),Z5320,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z6041 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R Z7437 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3725,Z7776,(R u8 Z160 8)⟩,⟨Z1018,Z4975,Z1018,Z1018⟩,⟨Z1815,(R (R Z5491 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6574,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,(R (R Z4110 u60 60) u124 124),Z455,Z455⟩,⟨(R u24 Z1206 24),Z5098,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2021 103),(R Z5607 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2764,(R (R Z6886 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z565,(R (R Z4359 u60 60) u124 124),Z565,Z565⟩,⟨Z1392,Z5224,Z1392,Z1392⟩,⟨Z2235,(R (R Z5783 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z3021 u60 60),Z7208,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4655,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6106,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R (R Z7456 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z7469 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z904,(R (R Z4683 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1565 29),Z5363,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z181,Z3735,Z7782,Z181⟩,⟨Z1029,Z4986,Z1029,Z1029⟩,⟨Z1826,Z5499,Z1826,Z1826⟩,⟨(R u113 Z2554 113),Z6650,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z472,Z4122,Z472,Z472⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5108,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5624 u102 102) u127 127),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u126 Z2778 126),(R (R Z6935 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z574,Z4378,Z574,Z574⟩,⟨Z1401,(R (R Z5232 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2240,(R Z5803 u102 102),Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),Z7242,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R (R Z7488 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z933,(R (R (R Z4727 u60 60) u124 124) u127 127),Z933,Z933⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R Z5409 u60 60) u124 124),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R Z2458 u16 16),Z6270,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z5022 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1850 104),Z5527,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2602 113),Z6770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z4171,Z501,Z501⟩,⟨(R u93 Z1292 93),Z5141,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R (R Z5669 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2840,Z6992,Z2840,Z2840⟩⟩,⟨⟨Z607,Z4443,Z607,Z607⟩,⟨Z1421,Z5263,Z1421,Z1421⟩,⟨Z2269,(R (R Z5857 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3235,(R (R Z7306 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7552,(R u65 Z69 65)⟩,⟨Z983,Z4923,Z983,Z983⟩,⟨Z1729,(R Z5434 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2505 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3825,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1140,(R Z5053 u127 127),Z1140,Z1140⟩,⟨Z1871,(R Z5553 u102 102),Z1871,Z1871⟩,⟨(R Z2652 u60 60),Z6805,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z530,(R (R Z4244 u60 60) u124 124),Z530,Z530⟩,⟨Z1337,(R (R Z5175 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2183,Z5712,Z2183,Z2183⟩,⟨(R u104 Z2883 104),(R (R Z7075 u16 16) u80 80),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z693 u16 16),Z4538,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1461 u124 124),(R Z5302 u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2297 45),Z5994,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R (R Z7410 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z7713,(R u65 Z117 65)⟩,⟨(R u24 Z1000 24),Z4954,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1787 u39 39),(R (R Z5461 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3885,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5583 u127 127),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u49 Z2693 49),Z6864,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨Z1370,(R Z5207 u127 127),Z1370,Z1370⟩,⟨Z2217,Z5743,Z2217,Z2217⟩,⟨(R u126 Z2978 126),(R (R Z7192 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4588 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),Z5328,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6058,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3428,(R (R Z7442 u16 16) u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R (R Z7473 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z908,Z4696,Z908,Z908⟩,⟨(R u29 Z1569 29),Z5369,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3756,Z7821,(R Z188 u72 72)⟩,⟨(R Z1036 u88 88),(R Z4993 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,(R Z5505 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z480,Z4128,Z480,Z480⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5114 u127 127),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 Z2115 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,(R (R Z6940 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z581,(R Z4386 u102 102),Z581,Z581⟩,⟨Z1407,(R Z5238 u102 102),Z1407,Z1407⟩,⟨Z2244,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7278,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7496,(R u1 Z42 1)⟩,⟨Z957,Z4907,Z957,Z957⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z5416 u60 60) u124 124) u127 127),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u104 Z2466 104),(R (R Z6309 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z256,Z3799,Z256,Z256⟩,⟨Z1095,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1095,Z1095⟩,⟨Z1854,(R Z5533 u102 102),Z1854,Z1854⟩,⟨(R u113 Z2612 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,(R Z4187 u127 127),Z505,Z505⟩,⟨Z1307,(R (R Z5145 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2165,(R (R Z5679 u102 102) u127 127),Z2165,Z2165⟩,⟨(R u24 Z2849 24),Z7017,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R Z614 u80 80),Z4470,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,(R (R Z5274 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2275,(R Z5865 u127 127),Z2275,Z2275⟩,⟨Z3273,Z7346,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7598,(R u1 Z89 1)⟩,⟨Z988,Z4931,Z988,Z988⟩,⟨Z1736,(R Z5442 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3845,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1146 u94 94),Z5060,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5566,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2664,Z6817,Z2664,Z2664⟩⟩,⟨⟨Z536,Z4254,Z536,Z536⟩,⟨Z1347,(R Z5182 u127 127),Z1347,Z1347⟩,⟨Z2187,(R Z5719 u102 102),Z2187,Z2187⟩,⟨Z2916,(R (R Z7081 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R Z4543 u60 60) u124 124),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1465 u124 124),(R (R Z5307 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2303 45),Z6014,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R (R Z7416 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,Z7735,(R u65 Z127 65)⟩,⟨Z1004,(R (R Z4963 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u103 Z1796 103),(R Z5474 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),Z6541,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1198 u88 88),(R Z5087 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5594,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2731 u125 125),Z6869,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z558,Z4328,Z558,Z558⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨Z2222,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2222,Z2222⟩,⟨(R u126 Z2991 126),(R (R Z7197 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z776,(R Z4606 u102 102),Z776,Z776⟩,⟨(R u29 Z1501 29),Z5334,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6078,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,(R (R Z7447 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z7477 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z923,(R Z4706 u127 127),Z923,Z923⟩,⟨(R u93 Z1590 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6194,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3761,Z7829,(R Z192 u72 72)⟩,⟨(R Z1040 u88 88),(R Z5003 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1840 u40 40),(R Z5512 u102 102),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2578 49),Z6730,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z489,Z4136,Z489,Z489⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5126 u127 127),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2133,(R (R Z5647 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u103 Z2816 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z591 u16 16),Z4408,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1411,Z5251,Z1411,Z1411⟩,⟨Z2251,(R (R Z5840 u60 60) u124 124),Z2251,Z2251⟩,⟨(R u126 Z3198 126),(R (R Z7296 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨Z61,Z3589,Z7524,Z61⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5422 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2478 104),(R (R Z6314 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u8 Z263 8),Z3813,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1107 24),Z5038,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1858,Z5538,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z4212,Z509,Z509⟩,⟨Z1323,(R Z5158 u102 102),Z1323,Z1323⟩,⟨Z2174,(R (R Z5695 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2867,(R (R Z7038 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4503 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,(R Z5281 u102 102),Z1442,Z1442⟩,⟨Z2283,Z5958,Z2283,Z2283⟩,⟨(R u126 Z3305 126),(R (R Z7398 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,Z7616,(R u1 Z99 1)⟩,⟨Z992,Z4938,Z992,Z992⟩,⟨(R Z1759 u102 102),(R (R Z5451 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3861,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1154 24),(R Z5064 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,(R Z5571 u127 127),Z1943,Z1943⟩,⟨(R Z2675 u124 124),Z6842,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z542,Z4276,Z542,Z542⟩,⟨(R Z1354 u94 94),(R Z5189 u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2198,(R (R Z5724 u102 102) u127 127),Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7153,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4555 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1472 29),Z5316,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z6030,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,(R (R Z7422 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7753,Z141⟩,⟨(R u24 Z1008 24),Z4972,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z1808 103),(R (R Z5480 u102 102) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),Z6554,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4080,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1203 24),Z5091,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2015 103),Z5602,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2756 u62 62),Z6877,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z562,Z4354,Z562,Z562⟩,⟨Z1389,(R (R Z5219 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2229,(R (R Z5771 u60 60) u124 124),Z2229,Z2229⟩,⟨Z3012,(R (R Z7201 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4620 u102 102) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5339 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,(R (R Z7452 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7484 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z928,(R (R Z4712 u60 60) u124 124),Z928,Z928⟩,⟨Z1606,(R (R Z5400 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2435,(R (R Z6234 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z207 1),Z3765,Z7834,(R u1 Z207 1)⟩,⟨Z1065,(R Z5011 u127 127),Z1065,Z1065⟩,⟨Z1846,Z5517,Z1846,Z1846⟩,⟨(R u49 Z2588 49),Z6759,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z497,Z4147,Z497,Z497⟩,⟨(R u29 Z1255 29),Z5133,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R (R Z5660 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u103 Z2823 103),Z6958,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z599,(R Z4418 u127 127),Z599,Z599⟩,⟨Z1415,Z5258,Z1415,Z1415⟩,⟨Z2260,(R (R Z5847 u60 60) u124 124),Z2260,Z2260⟩,⟨(R u126 (R (R Z3208 u94 94) u125 125) 126),(R (R Z7301 u16 16) u80 80),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7546,(R u65 Z65 65)⟩,⟨Z970,Z4917,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5427,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3820,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1120,(R Z5046 u127 127),Z1120,Z1120⟩,⟨(R u104 Z1862 104),Z5546,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2647,(R (R Z6791 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z518,Z4234,Z518,Z518⟩,⟨Z1330,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1330,Z1330⟩,⟨Z2178,(R Z5701 u127 127),Z2178,Z2178⟩,⟨(R u104 Z2872 104),(R (R Z7069 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4518 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,(R (R Z5295 u60 60) u124 124),Z1450,Z1450⟩,⟨(R Z2291 u124 124),Z5974,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3317,(R (R Z7404 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,Z7688,(R u1 Z103 1)⟩,⟨(R u24 Z996 24),Z4948,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1763 u102 102),Z5457,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2517 113),Z6414,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3880,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,(R (R Z5070 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1948 u40 40),Z5577,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2679 u124 124),Z6850,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z546,Z4300,Z546,Z546⟩,⟨(R Z1359 u94 94),Z5197,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨Z2946,(R (R Z7173 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4578 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),Z5321,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z7438 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z165,Z3726,Z7777,Z165⟩,⟨Z1019,(R (R Z4976 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1818,(R Z5493 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6578,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,(R (R Z4111 u60 60) u124 124),Z459,Z459⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5099 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u103 Z2022 103),Z5610,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2769 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z567,(R (R Z4360 u60 60) u124 124),Z567,Z567⟩,⟨Z1393,(R Z5226 u102 102),Z1393,Z1393⟩,⟨Z2236,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2236,Z2236⟩,⟨(R Z3023 u60 60),Z7209,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4662 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5357,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6110 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3460,(R (R Z7458 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35855 ok35855)
