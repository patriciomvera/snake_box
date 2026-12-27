import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 82472499068936) (lf 15637749927) (lf 15637749927)) (lf 44535120437257) (lf 130307497500845)) (node (node (lf 13624270987) (lf 8855401011470265925660) (lf 13624270987) (lf 13624270987)) (node (lf 16174817453) (lf 8781388847497343172622) (lf 16174817453) (lf 16174817453)) (lf 132506252353737) (lf 1135041812513980596)) (node (node (lf 86321931657349) (lf 116559507521576) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1998964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 3522847)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (lf 4362592311) (lf 15369543845) (lf 3178857))) (node (node (node (lf 11074084997) (lf 8855401009271242670104) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 6789149491433807593480) (lf 11611234443) (lf 11611234443)) (lf 1044949476249747592) (lf 131957436268774)) (node (node (lf 112711552966797) (lf 9297933719155262193694) (lf 112711552966797) (lf 112711552966797)) (node (lf 1089971177462849682) (lf 1212436) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 12544308438262509879316) (lf 135805122822326)) (node (node (lf 1237015) (lf 112161729380396) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 7305739406784581795878) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1826911) (lf 3277107)) (node (node (lf 122056462221454) (lf 138551351017536) (lf 122056462221454) (lf 122056462221454)) (lf 1581121) (lf 16040911015) (lf 3211639))) (node (node (node (lf 11208302727) (lf 7822176177757792567324) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 135249057988616) (lf 15906218155) (lf 15906218155)) (lf 100344827885064449117683724) (lf 16175177961)) (node (node (lf 95668115988618) (lf 8855355976573503766558) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 101166076067876) (lf 101716973625493) (lf 101716973625493)) (lf 12617996332616565440534) (lf 16107962560)) (node (node (lf 118209782161559) (lf 100067235512366) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 114361557975096) (lf 499755) (lf 499755)) (lf 193520556818512) (lf 3293509)) (node (node (lf 1026919682362613892) (lf 7896161338824648720460) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111747322053) (lf 8855486620552901755048) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 7822239228152575868956) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452267) (lf 8707800028486463782924) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 14161207443) (lf 7527046293573482151976) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 1605700) (lf 65424633258007) (lf 65424633258007)) (lf 761931) (lf 3457297)) (node (node (lf 31337759301653) (lf 112162266251316) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 9003074066341757288518) (lf 4094074909) (lf 4094074909)) (lf 7047258181) (lf 3391835)) (node (node (lf 1035927981531652230) (lf 2064508) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 118210990497927) (lf 62129722466349) (lf 92369177608216)))) (node (node (node (node (lf 1204357) (lf 112160387203096) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 91268592222216) (lf 15637749925) (lf 15637749925)) (lf 128106595147973) (lf 8855504637150434525356)) (node (node (lf 1946263557) (lf 138548935098396) (lf 1946263557) (lf 1946263557)) (node (lf 131954281660588) (lf 7674674275065304383502) (lf 131954281660588) (lf 131954281660588)) (lf 5839167571) (lf 2023543)) (node (node (lf 117108257235077) (lf 9298239969427482083368) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 91270471270436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241755165) (lf 3260709)) (node (node (lf 121506572181645) (lf 131953610063926) (lf 121506572181645) (lf 121506572181645)) (lf 4228309023) (lf 7047274567) (lf 3244397))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 8707610875103090622472) (lf 15771984011) (lf 15771984011)) (lf 15772262603) (lf 62129856946281)) (node (node (lf 918828892453707914) (lf 7527082316872943042590) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864341) (lf 114359142055956) (lf 64325255864341) (lf 64325255864341)) (lf 134705007206597) (lf 16980549869)) (node (node (lf 47832447000599) (lf 116559775957036) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 9002839861568947552294) (lf 101717107974297) (lf 101717107974297)) (lf 778327) (lf 3424567)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (lf 175926223028284) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 13355835527) (lf 94568469331996) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 101164465455116) (lf 12684992653) (lf 12684992653)) (lf 114912724082829) (lf 16175145169)) (node (node (lf 5435940873) (lf 117658348077086) (lf 5435940873) (lf 5435940873)) (node (lf 134702859460757) (lf 127554355527716) (lf 134702859460757) (lf 134702859460757)) (lf 135804116164759) (lf 3219847)) (node (node (lf 100615985488007) (lf 1425454) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 9003056044246666379320) (lf 1564861) (lf 1564861)) (lf 123709958095056) (lf 3244363)) (node (node (lf 10847144912192706764806) (lf 8855446073854818779212) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 117111478853765) (lf 7449976939) (lf 5829873772398985314328))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 7674521152677973508110) (lf 16040583343) (lf 16040583343)) (lf 5436448841) (lf 68727329300533)) (node (node (lf 29139004497941) (lf 95668786282536) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 1622086) (lf 135802102669491) (lf 135802102669491)) (lf 1827037) (lf 3424537)) (node (node (lf 1261038683667218452) (lf 1474612) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8389107741) (lf 135253889826896) (lf 8389107741) (lf 8389107741)) (lf 7315693605) (lf 3408225)) (node (node (lf 57727112241189) (lf 138552693194836) (lf 57727112241189) (lf 57727112241189)) (lf 117661167575174) (lf 110016382146554406048989228) (lf 7084324427007554584600)))) (node (node (node (node (lf 80273610948740) (lf 112160387203096) (lf 80273610948740) (lf 80273610948740)) (node (lf 12416524425) (lf 127552476479496) (lf 12416524425) (lf 12416524425)) (lf 128106595147913) (lf 1957999)) (node (node (lf 24740957888517) (lf 92369580261406) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691421747) (lf 8781541969884674048014) (lf 3691421747) (lf 3691421747)) (lf 14295916691) (lf 7986667575)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 7305739405685070168100) (lf 31339772813337) (lf 31339772813337)) (lf 16980386013) (lf 3309863)) (node (node (lf 120958896808076) (lf 138550679928886) (lf 120958896808076) (lf 120958896808076)) (lf 516127) (lf 7986798631) (lf 3285391))) (node (node (node (lf 2617319431) (lf 7084261378811794538524) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 8707691939896383438856) (lf 59926403915789) (lf 59926403915789)) (lf 1679437) (lf 1657386792662171728)) (node (node (lf 2080497671) (lf 100066161770526) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593337364) (lf 108861718052886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 990909030104334484) (lf 210014103650366)) (node (node (lf 87421443301523) (lf 116559775957036) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 8707908129171172032550) (lf 106115288703129) (lf 106115288703129)) (lf 15101321375) (lf 3391803)) (node (node (lf 10773348923201055662084) (lf 131954818023496) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1581245) (lf 13282160193960348811304) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 9297933718055750565916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 1146892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912724033677) (lf 7986913395)) (node (node (lf 149538950201356) (lf 116558836432926) (lf 149538950201356) (lf 149538950201356)) (node (lf 9002857885867424759956) (lf 1359910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553951430) (lf 3416479)) (node (node (lf 6715326495144419672198) (lf 123156980039726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 134153572876356) (lf 1564843) (lf 1564843)) (lf 1925349) (lf 3277139)) (node (node (lf 127005875314855) (lf 138552156323916) (lf 127005875314855) (lf 127005875314855)) (lf 954875284611965060) (lf 15906726059) (lf 7895909108658213191704))) (node (node (node (lf 7379454317793297612932) (lf 8855355975473992138780) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745468585) (lf 101164599672846) (lf 11745468585) (lf 11745468585)) (lf 62128917192777) (lf 139104664576213)) (node (node (lf 46732801122309) (lf 100066832859176) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 1704016) (lf 135802102669479) (lf 135802102669479)) (lf 1827019) (lf 3473693)) (node (node (lf 101715094462601) (lf 138550545711156) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123837) (lf 130857722298476) (lf 16980123837) (lf 16980123837)) (lf 16443580645) (lf 3514795)) (node (node (lf 31338833158153) (lf 138554572243056) (lf 31338833158153) (lf 31338833158153)) (lf 1646665) (lf 130307900154029) (lf 8855211858086892765208)))) (node (node (node (node (lf 2483200005) (lf 1245208) (lf 2483200005) (lf 2483200005)) (node (lf 8560118005452542083208) (lf 6789140484234552836104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107132035209) (lf 7449927727)) (node (node (lf 112711552835723) (lf 7527046288075924013086) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 135249460641806) (lf 16308936883) (lf 16308936883)) (lf 1744981) (lf 135805928259798)) (node (node (lf 7822230220957885309074) (lf 105564659515436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542185) (lf 127554355527716) (lf 35737953542185) (lf 35737953542185)) (lf 14832803997) (lf 3391789)) (node (node (lf 1288081174635470862) (lf 112163071557696) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 12819292335) (lf 15638257863) (lf 3539313))) (node (node (node (lf 2617434119) (lf 9297870667660967264284) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 108860778528776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 59928820162629) (lf 16175194345)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 108861718052886) (lf 99517816152213) (lf 99517816152213)) (lf 1098999269653250196) (lf 16175079617)) (node (node (lf 100615985504407) (lf 9298167914032467279916) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 108863999754296) (lf 864792845495992472) (lf 864792845495992472)) (lf 1585320401457348688) (lf 3473729)) (node (node (lf 99517413499013) (lf 123158724870216) (lf 99517413499013) (lf 99517413499013)) (lf 55531042086981) (lf 132506789388457) (lf 3539325))) (node (node (node (lf 4899282953) (lf 98966515908636) (lf 4899282953) (lf 4899282953)) (node (lf 11142328850567594852366) (lf 7674674273965792755724) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 130305886822541) (lf 16577880275)) (node (node (lf 10134659219) (lf 9298167906335885885470) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1507384) (lf 1499191) (lf 1499191)) (lf 1108007568553853078) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 105565196386356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 129755660517446) (lf 4362575917) (lf 4362575917)) (lf 1990891) (lf 3359063)) (node (node (lf 819750800968704134) (lf 1753174) (lf 819750800968704134) (lf 819750800968704134)) (lf 1630279) (lf 68726792478797) (lf 7895918115857467949080))) (node (node (node (lf 9597722763) (lf 131951865233436) (lf 9597722763) (lf 9597722763)) (node (lf 16174669993) (lf 130851414065166) (lf 16174669993) (lf 16174669993)) (lf 12396716473473078755400) (lf 139104664461493)) (node (node (lf 117108257235091) (lf 112161460944936) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 134154378182736) (lf 105015642742935) (lf 105015642742935)) (lf 6510321749) (lf 3408159)) (node (node (lf 101165338640532) (lf 105565330604086) (lf 101165338640532) (lf 101165338640532)) (lf 12684992669) (lf 15906676933) (lf 3228003)) (node (node (lf 10920724715757726105608) (lf 6051171642093026263048) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 57729796874311) (lf 139104396091565) (lf 7527091320773662916632))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855301930079440338968) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101716168335497) (lf 82472499068936) (lf 101716168335497) (lf 101716168335497)) (lf 57729259970569) (lf 139104127393965)) (node (node (lf 13624500363) (lf 117658213859356) (lf 13624500363) (lf 13624500363)) (node (lf 16174817449) (lf 9002749776382260445198) (lf 16174817449) (lf 16174817449)) (lf 131955422757064) (lf 1135041812513849524)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 2015350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369941) (lf 3178789)) (node (node (lf 1279072873654419468) (lf 9298077847537477845046) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 4362592303) (lf 9003074085041038983332) (lf 3211625))) (node (node (node (lf 13221568645) (lf 9298122867041077215256) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 7674593206973476683784) (lf 15772000427) (lf 15772000427)) (lf 1044949476249731208) (lf 131957436268718)) (node (node (lf 774704907278172292) (lf 95668115193886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 134150351650836) (lf 1482805) (lf 1482805)) (lf 102762974726246480931749908) (lf 2072701)) (node (node (lf 17044108140563) (lf 8265060173910305767468) (lf 17044108140563) (lf 17044108140563)) (node (lf 11511056563710483300376) (lf 7674674288259443916838) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 6510338135) (lf 3375413)) (node (node (lf 122058542669974) (lf 7896161332227578953792) (lf 122058542669974) (lf 122058542669974)) (lf 1441187619047702584) (lf 16577781959) (lf 3252619))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 78074720927756) (lf 12684992677) (lf 12684992677)) (lf 100344827939109294114947084) (lf 16175177937)) (node (node (lf 95668115988614) (lf 112160789856286) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025317) (lf 108862657576996) (lf 134702591025317) (lf 134702591025317)) (lf 12618104422856248672278) (lf 138554573062336)) (node (node (lf 100615985488019) (lf 105564793733166) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 9002947957855609290808) (lf 516139) (lf 516139)) (lf 193520556802128) (lf 3227975)) (node (node (lf 1026919682631049348) (lf 116561923440716) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 125907840344261) (lf 1049465172316979368) (lf 3473791))) (node (node (node (lf 110512261111943) (lf 100066027552796) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819226791) (lf 135249326424076) (lf 12819226791) (lf 12819226791)) (lf 8707854107422429315212) (lf 68727329415253)) (node (node (lf 14161436819) (lf 8855211866882985787432) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 127556503011396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778323) (lf 3490065)) (node (node (lf 31337759301641) (lf 112162266251316) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 127557308317776) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 3539291)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 127007083520135) (lf 68726792429645) (lf 8855193843688383250456)))) (node (node (node (node (lf 1138823) (lf 7822338305145354944536) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 101164197019656) (lf 101716168319113) (lf 101716168319113)) (lf 110514274869385) (lf 9298240007368015970476)) (node (node (lf 3020136461) (lf 7084306415907579953182) (lf 3020136461) (lf 3020136461)) (node (lf 131954281660584) (lf 8781478919489890746382) (lf 131954281660584) (lf 131954281660584)) (lf 12470512451469814947858) (lf 7986896983)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 8560036937906308562980) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3309861)) (node (node (lf 103364630315148) (lf 1490998) (lf 103364630315148) (lf 103364630315148)) (lf 516151) (lf 7986864231) (lf 3309933))) (node (node (node (lf 11074183301) (lf 6198817663272125448220) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 7305739390291907379208) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 13758980235) (lf 62129856946257)) (node (node (lf 918828892453707908) (lf 98966650126366) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 9002947938064399990804) (lf 64324987297813) (lf 64324987297813)) (lf 121510330671253) (lf 16980549821)) (node (node (lf 30238650327059) (lf 131952938975276) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719529) (lf 108862791794726) (lf 106115288719529) (lf 106115288719529)) (lf 6376054815) (lf 3211577)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 175926223028280) (lf 1908841) (lf 3219847))) (node (node (node (lf 11208417415) (lf 7822194192156302082076) (lf 11208417415) (lf 11208417415)) (node (lf 15906349229) (lf 107761535320076) (lf 15906349229) (lf 15906349229)) (lf 130305886871749) (lf 1974505)) (node (node (lf 5435924489) (lf 131951999451166) (lf 5435924489) (lf 5435924489)) (node (lf 134702322458773) (lf 101166210285606) (lf 134702322458773) (lf 134702322458773)) (lf 135804653068487) (lf 3260675)) (node (node (lf 118208171532423) (lf 138550143057966) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 108864805060676) (lf 1548467) (lf 1548467)) (lf 843877) (lf 3391821)) (node (node (lf 10847144912193109417990) (lf 123158993305676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 125908377247941) (lf 7315742795) (lf 7084252369413516525592))) (node (node (node (lf 756688309476966532) (lf 9298023790048298139676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040452239) (lf 82472901722126) (lf 16040452239) (lf 16040452239)) (lf 62128917192781) (lf 68727329169461)) (node (node (lf 46731190542357) (lf 95668786282536) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 127556637229126) (lf 105015777091735) (lf 105015777091735)) (lf 1810643) (lf 3375389)) (node (node (lf 1261038683667202056) (lf 138550545711156) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953559221) (lf 130857453863016) (lf 12953559221) (lf 12953559221)) (lf 7852564517) (lf 3440993)) (node (node (lf 31338833174537) (lf 131955757547606) (lf 31338833174537) (lf 31338833174537)) (lf 126457260597382) (lf 132507057873101) (lf 7527046284777389129752)))) (node (node (node (node (lf 2483101701) (lf 9298077831044803428376) (lf 2483101701) (lf 2483101701)) (node (lf 15637881001) (lf 129751499767816) (lf 15637881001) (lf 15637881001)) (lf 128107132035269) (lf 7584211051)) (node (node (lf 42334217805837) (lf 9297915704756752678942) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920813158069854226) (lf 8781587005880947834894) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 16309215443) (lf 13798700558169410289718)) (node (node (lf 117110136283269) (lf 98967589650476) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558569) (lf 8560118002699601379364) (lf 35737953558569) (lf 35737953558569)) (lf 15101304989) (lf 3326247)) (node (node (lf 990895282651824268) (lf 109964048269376) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953575607) (lf 6912794663) (lf 3375473))) (node (node (node (lf 1543626759) (lf 7526983236581629083676) (lf 1543626759) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 8781478916191355863048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 59928551710789) (lf 1657386792662138960)) (node (node (lf 3154370575) (lf 9297978755151535980574) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025196665124454420) (lf 1228822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1098999269653364884) (lf 16980517089)) (node (node (lf 100615582834835) (lf 9298113870836938735660) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973658265) (lf 9003056034351061729318) (lf 101716973658265) (lf 101716973658265)) (lf 14967038111) (lf 3350935)) (node (node (lf 10773348927599102173188) (lf 1638472) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1581241) (lf 13282160193960214593576) (lf 3441021))) (node (node (node (lf 1122313) (lf 95667980976156) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 129751768203276) (lf 1433647) (lf 1433647)) (lf 130306155323533) (lf 16577896691)) (node (node (lf 149538950201352) (lf 9298113863140357341214) (lf 149538950201352) (lf 149538950201352)) (node (lf 9002839869819446395028) (lf 127554489745446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 999917328870719638) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 9298167915131978907694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 135253084520516) (lf 1466539) (lf 1466539)) (lf 1990885) (lf 3375445)) (node (node (lf 100617059360903) (lf 131955623329876) (lf 100617059360903) (lf 100617059360903)) (lf 1026932878649892996) (lf 15772246187) (lf 85772107743256))) (node (node (node (lf 900812294652502150) (lf 112160655638556) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953444525) (lf 114358739402766) (lf 12953444525) (lf 12953444525)) (lf 6510223433) (lf 139104664576181)) (node (node (lf 83418980840614172431630340) (lf 100066832859176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 127557308317776) (lf 135802102669463) (lf 135802102669463)) (lf 1728715) (lf 3490077)) (node (node (lf 101715094446217) (lf 7527136373262611120182) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 135255903092846) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 3539297)) (node (node (lf 57728185999397) (lf 76974940848136) (lf 57728185999397) (lf 57728185999397)) (lf 44535120453701) (lf 139104396091621) (lf 94568200896536)))) (node (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 90169080578056) (lf 3154485291) (lf 3154485291)) (lf 1044949476249747652) (lf 13503521126143666995246)) (node (node (lf 95118293049477) (lf 94568603549726) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 8781695092272004923406) (lf 12282388627) (lf 12282388627)) (lf 64327135043605) (lf 135805928259766)) (node (node (lf 7822230218758660702340) (lf 9298023798844391161900) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 8707908128071660404772) (lf 35737953542169) (lf 35737953542169)) (lf 16980353229) (lf 3440941)) (node (node (lf 10551960982613777367054) (lf 9298077853035035983936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12819292319) (lf 15638257831) (lf 3178869))) (node (node (node (lf 4765048839) (lf 6346436651858344083484) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 114358336749576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 44535388872717) (lf 16175194345)) (node (node (lf 783713206178758790) (lf 109961766567966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 114359276273686) (lf 134702322573461) (lf 134702322573461)) (lf 1761367) (lf 16913400032)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495894168) (lf 8560181064089500958776) (lf 864792845495894168) (lf 864792845495894168)) (lf 1585320401457348688) (lf 3506497)) (node (node (lf 810742502202318980) (lf 138551887888456) (lf 810742502202318980) (lf 810742502202318980)) (lf 46734412128261) (lf 128108474212521) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567594819598) (lf 8707745985290935238668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8707854109071898132676) (lf 16577880243)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 127555697705016) (lf 31339772698647) (lf 31339772698647)) (lf 9076798001593970114710) (lf 3375377)) (node (node (lf 7896026205551422750854) (lf 105565196386356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 130855172161606) (lf 4362575901) (lf 4362575901)) (lf 133056612319460) (lf 3424599)) (node (node (lf 1035927981531660455) (lf 1835104) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1468229558448218118) (lf 68726792478765) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (node (lf 16174817455) (lf 134149948997646) (lf 16174817455) (lf 16174817455)) (lf 123709085556937) (lf 139104664330421)) (node (node (lf 99516339626131) (lf 9298077839840896450600) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 1900648) (lf 135802505322663) (lf 135802505322663)) (lf 6510321741) (lf 3440927)) (node (node (lf 828746454143238280) (lf 9298023804341949300790) (lf 828746454143238280) (lf 828746454143238280)) (lf 16980091053) (lf 15906676901) (lf 3260771)) (node (node (lf 11342766245) (lf 6124958618387998687240) (lf 11342766245) (lf 11342766245)) (lf 44535120453641) (lf 132507057627309) (lf 100065759117336))))) (node (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 8707538817509052563464) (lf 128105521160359) (lf 128105521160359)) (lf 57729796874249) (lf 9298240007368016167116)) (node (node (lf 909820592747806859) (lf 131951865233436) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105564794618024) (lf 8560036925811680657422) (lf 105564794618024) (lf 105564794618024)) (lf 131956429430988) (lf 1103514964915290292)) (node (node (lf 117108525703317) (lf 9298167911833444024360) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 129757942218856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820701) (lf 3195173)) (node (node (lf 1279072875734867988) (lf 116560447045686) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 4362592287) (lf 1892455) (lf 3178861))) (node (node (node (lf 10000375941) (lf 131951596797976) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 91268592222216) (lf 11745452171) (lf 11745452171)) (lf 1663051) (lf 131957436235950)) (node (node (lf 918820095354028164) (lf 95668115193886) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 7674674278363839266836) (lf 31339638464533) (lf 31339638464533)) (lf 134704470319301) (lf 1711436585662906428)) (node (node (lf 30238650343447) (lf 112161729380396) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 8560118003799113007142) (lf 106115288719541) (lf 106115288719541)) (lf 794719) (lf 3391797)) (node (node (lf 122058542669966) (lf 116561118134336) (lf 122058542669966) (lf 122058542669966)) (lf 1441187619047702584) (lf 16577781927) (lf 3342711))) (node (node (node (lf 10134610055) (lf 6715389547731715719196) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 6789041407241773760524) (lf 11611185293) (lf 11611185293)) (lf 100344827939109294114897932) (lf 1974509)) (node (node (lf 1006739465) (lf 9298077834343338311710) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025301) (lf 114360215797796) (lf 134702591025301) (lf 134702591025301)) (lf 135804116164807) (lf 3187075)) (node (node (lf 118208171532435) (lf 112161863598126) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 135252279214136) (lf 417835) (lf 417835)) (lf 15101321425) (lf 3293511)) (node (node (lf 1368103) (lf 9298113888429124780108) (lf 1368103) (lf 1368103)) (lf 112713432342661) (lf 1080992019110232232) (lf 3506559))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745419407) (lf 8707908114877520871436) (lf 11745419407) (lf 11745419407)) (lf 8707854109071898083468) (lf 68727329415221)) (node (node (lf 945853788350218387) (lf 94569274638376) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957927) (lf 129755526299716) (lf 101717107957927) (lf 101717107957927)) (lf 778315) (lf 3522833)) (node (node (lf 31337759285257) (lf 9298077846437966217268) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 130855843250256) (lf 4094009373) (lf 4094009373)) (lf 7852630117) (lf 3318163)) (node (node (lf 31338833174565) (lf 9298167936022699835476) (lf 31338833174565) (lf 31338833174565)) (lf 127008023044231) (lf 68726792233005) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 7896125281440327368728) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 114358336749576) (lf 128105521160357) (lf 128105521160357)) (lf 128107132035271) (lf 9298226494919463764140)) (node (node (lf 5167620109) (lf 92369580261406) (lf 5167620109) (lf 5167620109)) (node (lf 131954281644200) (lf 107761669537806) (lf 131954281644200) (lf 131954281644200)) (lf 14430150867) (lf 7986896951)) (node (node (lf 99516339626117) (lf 95669054717996) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 8707610890496253411364) (lf 35737953558581) (lf 35737953558581)) (lf 15101305045) (lf 3162407)) (node (node (lf 120956816359564) (lf 116560447045686) (lf 120956816359564) (lf 120956816359564)) (lf 4228243487) (lf 7449927751) (lf 3162479))) (node (node (node (lf 13221666949) (lf 6346391615862070296604) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7674674271766769500168) (lf 1417261) (lf 1417261)) (lf 15772246155) (lf 62129856913489)) (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 91269531746326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 134704470204565) (lf 1139544861982818492)) (node (node (lf 47830836371475) (lf 1409068) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719513) (lf 114360350015526) (lf 106115288719513) (lf 106115288719513)) (lf 778271) (lf 3277113)) (node (node (lf 29140078338053) (lf 138551351017536) (lf 29140078338053) (lf 29140078338053)) (lf 175926223011896) (lf 62129453998121) (lf 3375485))) (node (node (node (lf 13355901063) (lf 8855211860285916020764) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 108861046964236) (lf 15906218125) (lf 15906218125)) (lf 112713566560397) (lf 16175145169)) (node (node (lf 149534520999944) (lf 1294366) (lf 149534520999944) (lf 149534520999944)) (node (lf 6936804533563976614036) (lf 108862791794726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 122609976533143) (lf 3293443)) (node (node (lf 118209782210711) (lf 116559910174766) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 114362363281476) (lf 1548459) (lf 1548459)) (lf 1594336947366314084) (lf 3457357)) (node (node (lf 100617059377319) (lf 9298167931624653324364) (lf 100617059377319) (lf 100617059377319)) (lf 117111747289221) (lf 16040960235) (lf 7526974227183351070744))) (node (node (node (lf 900803497552822404) (lf 109961632350236) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971431) (lf 8781325797102559870990) (lf 131403384971431) (lf 131403384971431)) (lf 6510223437) (lf 64328208916533)) (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505339063) (lf 129755660517446) (lf 135802505339063) (lf 135802505339063)) (lf 1810635) (lf 3391773)) (node (node (lf 84122774184073) (lf 116560312827956) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 134155988795496) (lf 12953559213) (lf 12953559213)) (lf 6778560549) (lf 3473761)) (node (node (lf 57728185999399) (lf 131956428636256) (lf 57728185999399) (lf 57728185999399)) (lf 1035945575462789254) (lf 139104127639757) (lf 94568200896536)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 130851011411976) (lf 15637749897) (lf 15637749897)) (lf 114912455598217) (lf 7584210991)) (node (node (lf 95118293049483) (lf 6641602572536254922782) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 127552879132686) (lf 12282405043) (lf 12282405043)) (lf 14430134419) (lf 135805995245751)) (node (node (lf 6641530511650192507012) (lf 7084369473998944649260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 8707691955289546227748) (lf 35737953558553) (lf 35737953558553)) (lf 14832804045) (lf 3457321)) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (lf 12953575599) (lf 16040927463) (lf 3408241))) (node (node (node (lf 2617368583) (lf 7822131141761518780444) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 7674728314962298044424) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 42336231399437) (lf 1657386792527921232)) (node (node (lf 25840603750411) (lf 7527136360068471586846) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740181) (lf 101165136543766) (lf 101716973740181) (lf 101716973740181)) (lf 1098995421161226388) (lf 16980517057)) (node (node (lf 118207768879251) (lf 8855446056262632734764) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288604825) (lf 9003074048749571244070) (lf 106115288604825) (lf 106115288604825)) (lf 123160269340830) (lf 3375425)) (node (node (lf 10773348927599370608644) (lf 138551887888456) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1613893) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 2751668233) (lf 95667980976156) (lf 2751668233) (lf 2751668233)) (node (lf 61026049777679) (lf 130851279847436) (lf 61026049777679) (lf 61026049777679)) (lf 130306960629957) (lf 16443662547)) (node (node (lf 149538950184968) (lf 117658348077086) (lf 149538950184968) (lf 149538950184968)) (node (lf 9002857884217955877012) (lf 108863999754296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568553951382) (lf 3514795)) (node (node (lf 7896026205551489900690) (lf 138550143057966) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 104466222563498) (lf 114362497499206) (lf 104466222563498) (lf 104466222563498)) (lf 1925351) (lf 3391829)) (node (node (lf 127005875364007) (lf 1736788) (lf 127005875364007) (lf 127005875364007)) (lf 1026937276696404100) (lf 1071986469458493610) (lf 6346391613663047041048))) (node (node (node (lf 900812294652502148) (lf 9298077833243826683932) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174669997) (lf 1163278) (lf 16174669997) (lf 16174669997)) (lf 7583965257) (lf 134706483601589)) (node (node (lf 86321931657363) (lf 105564391079976) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 129756331606096) (lf 100617327796375) (lf 100617327796375)) (lf 122060556353738) (lf 3522845)) (node (node (lf 828746454143238280) (lf 105565330604086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 135256305746036) (lf 12685058205) (lf 12685058205)) (lf 15638241445) (lf 3162467)) (node (node (lf 57727112224777) (lf 6789032397843495747592) (lf 57727112224777) (lf 57727112224777)) (lf 57729259987013) (lf 132507057823949) (lf 9297933715856727310360)))) (node (node (node (node (lf 9463472261) (lf 8855392002071987912728) (lf 9463472261) (lf 9463472261)) (node (lf 7181017131) (lf 8560027915313891016712) (lf 7181017131) (lf 7181017131)) (lf 936859236700815496) (lf 132507192090799)) (node (node (lf 112710479093893) (lf 8855211861385427648542) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 9003083042754686468110) (lf 16308953267) (lf 16308953267)) (lf 12544308438262509879364) (lf 135805928128694)) (node (node (lf 7822230220957683957892) (lf 109962706092076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638497305) (lf 9003056033251550101540) (lf 31339638497305) (lf 31339638497305)) (lf 14832738461) (lf 3457325)) (node (node (lf 105014031999119) (lf 116561118134336) (lf 105014031999119) (lf 105014031999119)) (lf 12819226783) (lf 16577847527) (lf 3277173))) (node (node (node (lf 9597689991) (lf 7527028272577902870556) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 127552476479496) (lf 11611234469) (lf 11611234469)) (lf 59928820162573) (lf 1974511)) (node (node (lf 86871016292486) (lf 112160789856286) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916265447573) (lf 127553416003606) (lf 103916265447573) (lf 103916265447573)) (lf 65426781003799) (lf 16913400000)) (node (node (lf 100615582834823) (lf 98967723868206) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845361676440) (lf 8707755016679445807160) (lf 864792845361676440) (lf 864792845361676440)) (lf 193520556818524) (lf 3522881)) (node (node (lf 1026919682631073957) (lf 116561923440716) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11953940561512800755716) (lf 1080992019110461640) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 7084369465202851627036) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 108861046964236) (lf 11745452199) (lf 11745452199)) (lf 8117504253868195217548) (lf 16309182643)) (node (node (lf 14161191059) (lf 9298239963929923944478) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 108864805060676) (lf 65424767508519) (lf 65424767508519)) (lf 778333) (lf 3408145)) (node (node (lf 1253401) (lf 8855337974269622157364) (lf 1253401) (lf 1253401)) (node (lf 8389140541) (lf 134153707094086) (lf 8389140541) (lf 8389140541)) (lf 1876069) (lf 3490135)) (node (node (lf 1035923583082487942) (lf 1966192) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12027736550504451858438) (lf 68727060930637) (lf 9297870665461944008728))) (node (node (node (lf 13624254603) (lf 116558702215196) (lf 13624254603) (lf 13624254603)) (node (lf 12953428137) (lf 6125057700878335901710) (lf 12953428137) (lf 12953428137)) (lf 132505178579145) (lf 134705544077493)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 1933420) (lf 135801968320663) (lf 135801968320663)) (lf 8389402717) (lf 3473695)) (node (node (lf 101165338640520) (lf 109963377180726) (lf 101165338640520) (lf 101165338640520)) (lf 16980091037) (lf 16443547845) (lf 3309923)) (node (node (lf 12416524455) (lf 6789041405042750504968) (lf 12416524455) (lf 12416524455)) (lf 57729259986953) (lf 139104127590605) (lf 100065759117336))))) (node (node (node (node (node (lf 1138821) (lf 9298023787849274884120) (lf 1138821) (lf 1138821)) (node (lf 11342749833) (lf 90169080578056) (lf 11342749833) (lf 11342749833)) (lf 114912455614661) (lf 9298240007368016167084)) (node (node (lf 1155085) (lf 9298239962830412316700) (lf 1155085) (lf 1155085)) (node (lf 131953073684648) (lf 8781397854696597929998) (lf 131953073684648) (lf 131953073684648)) (lf 131956429430984) (lf 1135041811574325428)) (node (node (lf 99516071190661) (lf 131952670539816) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 6789149506826970382372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 3227941)) (node (node (lf 1279072875734867980) (lf 117659958689846) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 532543) (lf 7449944167) (lf 3195245))) (node (node (node (lf 11074117765) (lf 9298239960631389061144) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 8560036922513145774088) (lf 15772016811) (lf 15772016811)) (lf 1486246156249423882) (lf 1974385)) (node (node (lf 918828891447050372) (lf 7379508364282998194206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 108861583835156) (lf 64325255864357) (lf 64325255864357)) (lf 117112149942421) (lf 1711436585126035516)) (node (node (lf 47830836387863) (lf 9298077842039919706156) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974313) (lf 8707691956389057855526) (lf 101717107974313) (lf 101717107974313)) (lf 6510338079) (lf 3424565)) (node (node (lf 999903581552427150) (lf 9298113881832055013440) (lf 999903581552427150) (lf 999903581552427150)) (lf 1441187619047702584) (lf 15503777959) (lf 3449251))) (node (node (node (lf 11208351879) (lf 7527046286976412385308) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 82472767504396) (lf 15906218149) (lf 15906218149)) (lf 114912724082885) (lf 16175177937)) (node (node (lf 5435940877) (lf 116558836432926) (lf 5435940877) (lf 5435940877)) (node (lf 103915996881045) (lf 1343524) (lf 103915996881045) (lf 103915996881045)) (lf 118211661586583) (lf 3195139)) (node (node (lf 118209782145171) (lf 131953073193006) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371881738282) (lf 8707908139066776682552) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15101305041) (lf 3342663)) (node (node (lf 10847144907794660253702) (lf 117661435084876) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125908377215173) (lf 1080992018976014504) (lf 3539327))) (node (node (node (lf 110511187370117) (lf 7822284264148849655836) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452263) (lf 8781316789903305113614) (lf 16040452263) (lf 16040452263)) (lf 1712209) (lf 68727329300565)) (node (node (lf 1220629) (lf 9297933724652820332584) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 114362497499206) (lf 101717107957911) (lf 101717107957911)) (lf 1558297154291384394) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 131953475846196) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8389107757) (lf 134154378182736) (lf 8389107757) (lf 8389107757)) (lf 7315693637) (lf 3375457)) (node (node (lf 22542605918217) (lf 131955623329876) (lf 22542605918217) (lf 22542605918217)) (lf 126458200129735) (lf 110016824881924623630630988) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204363) (lf 8855355973274968883224) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 1114120) (lf 128104447385737) (lf 128104447385737)) (lf 114912455614601) (lf 9298240007367613317292)) (node (node (lf 5167751181) (lf 8855193846986918133790) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 108861181181966) (lf 1466419) (lf 1466419)) (lf 16309199059) (lf 7986798679)) (node (node (lf 117108525670533) (lf 95669054717996) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 9002758795676143108132) (lf 31339772813353) (lf 31339772813353)) (lf 15101305037) (lf 3211559)) (node (node (lf 120958896808084) (lf 131953610063926) (lf 120958896808084) (lf 120958896808084)) (lf 516143) (lf 7449927719) (lf 3211631))) (node (node (node (lf 13221798021) (lf 6715326497336932417564) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 8560117987306438590472) (lf 59926403964941) (lf 59926403964941)) (lf 128656552321162) (lf 62129722695761)) (node (node (lf 2080497675) (lf 8855256897381701435422) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337380) (lf 101165136543766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1098999269653364932) (lf 210014640521278)) (node (node (lf 47832447049751) (lf 138550008840236) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107875993) (lf 127554489745446) (lf 101717107875993) (lf 101717107875993)) (lf 15101321431) (lf 3359035)) (node (node (lf 55528894341157) (lf 112163608428616) (lf 55528894341157) (lf 55528894341157)) (lf 1581247) (lf 13282128667113555558440) (lf 3391869))) (node (node (node (lf 13356032135) (lf 94568469331996) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 114358605185036) (lf 130303739076749) (lf 130303739076749)) (lf 130306155323589) (lf 1974481)) (node (node (lf 1225023080049508360) (lf 138549069316126) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9002857885867424759972) (lf 114360350015526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804116066455) (lf 3326211)) (node (node (lf 118209782145159) (lf 117659421818926) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 127556503011396) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 3244369)) (node (node (lf 100616656707719) (lf 131955086458956) (lf 100616656707719) (lf 100616656707719)) (lf 1026937276964864197) (lf 15906726091) (lf 85772107743256))) (node (node (node (lf 900812293645844612) (lf 112160655638556) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 91268994875406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7583965261) (lf 13724904574675183108148)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 130855172161606) (lf 101717107859607) (lf 101717107859607)) (lf 1827027) (lf 3440925)) (node (node (lf 101715094462613) (lf 131953475846196) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 135255500439656) (lf 12953559197) (lf 12953559197)) (lf 15906709733) (lf 3490145)) (node (node (lf 57727112241161) (lf 9298240000213807661152) (lf 57727112241161) (lf 57727112241161)) (lf 126458200121478) (lf 139104127639725) (lf 7895981166252251250712)))) (node (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 6125057697579801018376) (lf 128105521160329) (lf 128105521160329)) (lf 128106595131529) (lf 7449960495)) (node (node (lf 112710479093899) (lf 7084324430306089467934) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 130851414065166) (lf 12148170899) (lf 12148170899)) (lf 1089988771796639890) (lf 135805189939383)) (node (node (lf 7822122132367603810436) (lf 100067101294636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 9002839860469435924516) (lf 31339772715033) (lf 31339772715033)) (lf 16980353237) (lf 3375405)) (node (node (lf 1288081174635470870) (lf 8855355995265201438784) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12953575583) (lf 16577798375) (lf 3482023))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 107761266884616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 59928551710733) (lf 132507192107241)) (node (node (lf 96217938911371) (lf 7822284265248361283614) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 107762206408726) (lf 134702591025331) (lf 134702591025331)) (lf 9003002017000365523092) (lf 16980385985)) (node (node (lf 87421443301511) (lf 123156845821996) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992488) (lf 7674737348549831868472) (lf 864792845495992488) (lf 864792845495992488)) (lf 1843297) (lf 3408193)) (node (node (lf 99517413531813) (lf 117661166649416) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 128108608430249) (lf 3506557))) (node (node (node (lf 4899151881) (lf 7379508363183486566428) (lf 4899151881) (lf 4899151881)) (node (lf 11142328842320922066958) (lf 8707610877302113878028) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 121509793800333) (lf 16443662515)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 114361557975096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1108003719927611542) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 100067638165556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 127556637229126) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 3424597)) (node (node (lf 127005338427527) (lf 138552693194836) (lf 127005338427527) (lf 127005338427527)) (lf 1026937276964839556) (lf 1941613) (lf 7526983234382605828120))) (node (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 12953444521) (lf 129751902421006) (lf 12953444521) (lf 12953444521)) (lf 7584096337) (lf 139104664461525)) (node (node (lf 99516071190675) (lf 105564391079976) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 130855843250256) (lf 135801968418983) (lf 135801968418983)) (lf 1810525) (lf 3359007)) (node (node (lf 84122707067016) (lf 7822284278442500816950) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980091061) (lf 9003074085033454960744) (lf 16980091061) (lf 16980091061)) (lf 16443613413) (lf 3195235)) (node (node (lf 57728185999369) (lf 78074452492296) (lf 57728185999369) (lf 57728185999369)) (lf 40136939708425) (lf 139104396091597) (lf 98966247473176)))) (node (node (node (node (lf 10000343173) (lf 9298113859841822457880) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 8707601867903835865096) (lf 11745468587) (lf 11745468587)) (lf 1044945627757707400) (lf 132507192058031)) (node (node (lf 112711552835717) (lf 94568603549726) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 9076870019049658892302) (lf 16308920467) (lf 16308920467)) (lf 12544200348022960848916) (lf 1112522164304265398)) (node (node (lf 7822230220957885309060) (lf 109962706092076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953443865) (lf 9003074047650059616292) (lf 35737953443865) (lf 35737953443865)) (lf 16980353181) (lf 3457327)) (node (node (lf 104464276177038) (lf 1572928) (lf 104464276177038) (lf 104464276177038)) (lf 864796144030826654) (lf 16040911047) (lf 3162487))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 134149546344456) (lf 11611234445) (lf 11611234445)) (lf 59928551661581) (lf 16175177961)) (node (node (lf 95667109314694) (lf 7822338308443889827870) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859493557) (lf 91270471270436) (lf 134702859493557) (lf 134702859493557)) (lf 65426780905495) (lf 16913268928)) (node (node (lf 118207768879239) (lf 7084369475098456277038) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 8781541992974418231352) (lf 516157) (lf 516157)) (lf 1585320401457348688) (lf 3547567)) (node (node (lf 1026915284316102788) (lf 1671244) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 11953940565911115702276) (lf 1080992019110461608) (lf 3408255))) (node (node (node (lf 92919001325703) (lf 100066027552796) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745452175) (lf 8707754992490189996044) (lf 11745452175) (lf 11745452175)) (lf 8707800064226900869260) (lf 1108019665060905138)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 114362363281476) (lf 65424767508503) (lf 65424767508503)) (lf 761939) (lf 3440913)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 135253218738246) (lf 4094074925) (lf 4094074925)) (lf 7315726437) (lf 3359067)) (node (node (lf 1035927981128999046) (lf 138554572243056) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 127008023060679) (lf 68727060930605) (lf 6346436649659320827928))) (node (node (node (lf 11476787339) (lf 9298113862040845713436) (lf 11476787339) (lf 11476787339)) (node (lf 16174653609) (lf 8560027918612425900046) (lf 16174653609) (lf 16174653609)) (lf 132506252353741) (lf 1135041812513980628)) (node (node (lf 117110136283283) (lf 1376296) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 1949806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3490079)) (node (node (lf 101165338624136) (lf 7822338321638029361206) (lf 101165338624136) (lf 101165338624136)) (lf 1564735) (lf 16443547813) (lf 3342691)) (node (node (lf 11342766217) (lf 8559928836122088685576) (lf 11342766217) (lf 11342766217)) (lf 57729796874309) (lf 139104127590573) (lf 9297978751853001097240))))))
set_option maxRecDepth 524288 in
private def p23081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166466a4cf98ca61a6267bc21500e533d62c683da99b7166420883ea897331c4328869319b61c4a25ac4b509d612e2679c519031933c62b88cef8b2e16fa676c4f319d713c42684ce9803a01ba66bc41719ad072616d81c899cf0af415a835499cb17242f4445788ae113427a4cd58ae63352671c4c509e9090612f824119c301fc1154cdf828205f266ec6a90d790bee17b82fb06a9336e39987a48f531eac3bb854c8f3f1ea43cf4cd98b32102466bc5730b8531c62c88c7099ab10242de4cd385e2077a668c59b0ade0804667c6410b7d333626c86049997194c354867e9993133427a4cc78dda1be2662c22706a9330e2cd82011983192c2df42058b36081265dc7451976071a65fc21100e532f6124823f06a932ee3b28710997313c422d44d98ab219fa26bc4d709de136260fc04f183d32de24684d4860f194c2be855a860b0c141a78306996b19fc14c8682996700240028150996300140a942d780920faa169c2d706960b4a657c50d195b14bc2a44bfd809e2ff2655c13b0a661352654c47b0d0d329e20985730b79059600e806b0016029a0accad902ca2a820aac159001a0552652c3191939328e6518ca5159207c456d4ca583ea07dc5604ca39422282c0f98a069943009c0dd4c9f870a149c62a4c9d8fee0c7c4ad4c9b81b204525dec66b10f91a1e28685488d071a1c2a986828c1f003c04b8bbc8c17183c2a8860a993311ec2878464992f141c04784e10bca08e464ac7b50e3b1e5c38e45af8b1216ba649c5810385324625384f4991f01e40514c8d8ca61a02645c6530afa1a02644c349190f14c40d24c8587320bfa5d7c0d902a509665d782588363005c11881b09907036408d4c8182220b4263fc079017d31ee03c80a68d43196c150469d8d3a155c35040fd81fa31ea63ec5a503c11ca6286850f07ad0b8e17187c10f4e1ca263dc519031d0bce17984d298f314c42a44c7780f202f263ac2b5022931ce110801098e30b740e44c6f8b260f6a3cec7090f221e72636c29506a931ae006800f01791d5e3d3875698d3008c1ea4c678cba0d52632c5950b7d318e38581b48f5f0e0c1d246d18f5e1b44630c7690a79317e2ca85bc98bb195427a4563854a158c00c81b298b7036408b4c59827602ae29981a6815302a400380aa98af11b40684bb587362ed262ac4410a79314e28a83c108b931461c48125032d30ce1c18c328db319dc338855a89c30d9c2f286a6888b14fc220c3a905871dbc3b8873a841711042708444823f130c36986fa82330464004811e80eb00842bf82c304160702039c075000a01ca364c02d07a11b1e36c80030d921b1a627c07d0892029a605c04d1815313629f8c4b8d6231265cb8766988f1dac374c7a70dd1302e2678c0a988b15cc1e7420585de08140ef4c43848e15ec0df4c418c9e121a61fc64d095310342e244a5894a12a427a4c3d8ae216fa61dc29d06a930e628a8460986f16641f64c35852a0c02619c35d07511cae382872a98630eb44398c2f811e213a396c7910e5930b601780109857123427a4c298af211541eb46478c8e120a3c6c7a90f19309e2c0802f07a51d063b287408e0b1eac3824c258b320faa611c0db06a9308601582cb02353056131825d06a91c0604080bc8daf1c0429f86d70ee51bde60a86f6983f169c1f54c1d8b4a077a60dc0d902a1306623d8548971f144c5c74c1786f20eaa60ac7bd0ecd304e08780fd0021304607c81090021303e2ac8680875714641d54c0d8a2a12c2605c5a307dd30263ae853e980f169c1f74c058b4e0782601c50f08f61172373c7910dcd1e263d187889803194c33f4bff8a1e11725fec5a703bd1d663de875897f71bb43b447198f621c623aecba50ed11d6e3b8875c8da71b4c3ad4bf98a3a2fde1b781908e171d043b2870a97eb146c2314b918a3a2e425f9c13b02f92fc628f837d03212fbe3c986308f771c9c3d387b28e471eec3de872297db165c2de45c78a9e1a6a2e2c5c50a9e171a5f5c5570ab218825f4c54f0aa218825f3c6f30f6d1e4e3dd87bd0f252f261b28bc897cb2e5c3d64be386122f861a9826e97bf02740c84bdd869a09ba5edc42b09e92f661bd86030d592f5e01e806f000e02f25eac04501792f4e39b86ed8f621bb25e8cbc107491b8e39d80d10dab1b543714bcf817206925e6c7370e4b1ec43924bcb81ce19842594bc98a16177c3534bc7852a2f1610f837306a92f0e285818497832e9439b4bbf86ea040c0c74bbd832206341ba811a97770cbc0be4bb98a161a925dbc10b02fd2ed609c81a28e1b15c42de46258afa0f52311c7a90e19030e31185550c490306060800b01851dd63e383a50e7b1b5c39e46c58d8a1dd42a64baf975e1ac25d9c05f176304f40be4baf8f861c7e3cb871e975b0e5435e4bab81b200425d4c48d09652e9e31886a70f2a2e963d887ae97470e141d48ba183322e7e39a8b9d8f7a1bda5cdc7c50dff1dc437f4b998db62e5e3de87ba972b0ea45c9c7bb0f7a1cd25c8c0a1171f0de40c84b8d8a4e23325c5c38317130d6c1d4808b0e76061c379c6d50de52e1e0458187170b03445c1c6ed0f621b721d6c08b011a24921d5c105031d0cfe1d6833f07552e0627f835b03092dfe2938385032d2df6034817e96f310a422d454396f227722a0c54309ba15025bdc31507020eaa5bcc46b137d) (q (ReplayFast.packedGroup 6 0x64a70ac4f309e213521a0c19904771bdc29e423784760d0411b4e1386ca022c0c34e11891212820cdc3910335380e28f8e02996b32d4166423986b208e2707c57f0385381628f8e0499e704146794df186ea37c2706c1cd0609382e08284b09c1304fc0be4e078a262efa702c1031c070df40c74e0197261aba6ffc21b0edd37f624a80e49bf7007c0374df9808e07623abc7570f6537de30a8df5872214b43584df3820e00426f8c103031537be28386a69bdb03746f5c659092d066e5cd819a9bd3012c0ec471b86be0a4418781ab055a1c6c11d4de78afe15ec3564239843608e2270c50709c137961be83aa8e371c9c38d47bb8cd61eea6f1c0e7093d1d5e3ab84a09bc3074c6424ddf870e1aba3cac3190f5d1d6e1b1866b0d4918c63ad84c288872fbc31884e508861e526eec3190749376e30a86b09bb30a541684dd789e211826eac57907a9374e5e886a49ba31a240908304839f073c17f4dcf97821a9a6e6c513171e063c012809501ea00423ddc3630f761a926e5c57d07a5372624880e49b8f15ec0e04dc5866a017c0be4dc3836e0b3a6e0c48d09a536fe2d884609b7b042c1684dbb8c2a2fba6dcc7330a712fbe5f786b088871d2c2214db78a622ed26dac3910d5e36ce5cd81989b63168c1f34daf8d2227aa6d6c0e903091eee3dd82b09b5704440c748878bca221a6d4c5131949369e34886ae9b4b13bc257475b8eb61f126d1c5a3097106f62bf81bc8e9b1ed43a684429b4312cc2578d9f805a1ec26cec5590c09366e01581ba9b33048434483029b2f144c5fb4d958a2606426c9c04d07d1315e04780b30332315c37ec6e10df90b961cc82e504dd36460b68bae9b1f15d46c6c021037d2f3e2088bce8e5735cc153872a8313009408e818909e92eae0228baa9b17164c0e34d8981b60a8231dc5750c75361e13e81c28e2f1cbc38b82389b0b009c0df4d83875e0d526bcc5811af10836015820c9b0314cc0d246578cae0a82165c02b0afe0b2c0e04d7f80520f42266c4cd07dd35f62c0802f07ad35ee2ac85510d0935e601783d49aef111c27a4be3805a2f8a693c0291a4d08361068575058207026b9c2a71ae535d60268c24877b15b41de4d738ad606ca6b8c64d0b8935be21485d49adb0a54181472b8e560c826b5c1e30b8907262d381dc807300e40e44d698afe07026b3c29507320c0a6b2c4e909a9358e2a781be9ac3042c5d44071807e05c40384d5f8aea06fa6aec50d0962356e27785489993131c6644323854a158c39583228c73165431c4d598b0207022e0c64d0b81355e011841500dd35562c081be9aa709140df4d51804206ea687c0411a1d336e0218cda9a9f008c20b806e9a9b040c232c3750a3a063a22fc45f09da11926a5c39b0605352629e86cb0ed1351e14a82cc9a8b16940ee4d43844e156a6a0c36b059d34fe25683d69a7b15543024d3b80f608aa69ccbe918c918de2ca856f0c6e16fa31dc63b18c934de2b785be930f0ecc14648c9919204944c34d358dda2e02699c01d00d534c62cf83ee9a5f14342584d2d8a1e116a68fc349061134362b983d29a0f165c2e14cbb8082347a652c36f031d325e1cb819e8c7318e42de4c758b2e33e262fc29b01c916ce25884f308b916c627885488b4307fc02085a08a9716cc2a585b097d714c40d04be3895a18925efc04307d12f3e0218c36970f10ac04247bd87322f8a3d8c57907a51e9e32585c48f472fa462f479797d6342a3c8c39b190d1b9e289818c8b43099c2d081dc80071b9c001477f8b4e0fb23bec4ff0a791dee0fe8d068ef30d945c347718b1a32ea3b7c367192d1d9601e8d0c80630b740184763874232923b0c0db18e91d7e28e8bde8e7f0e745e746f58e7e1bd2372c73f0dc91cce3b8876e8d9f1ccc36746cd8eca1b323a2c7650e891d363cb874c8e2b1e5c38a46e18f2e1b82393c7a70e4d1b2e3d886ca868f1ec41a3474b8f621d2a390c7bd0e41122e3c8848a85271e4414944278f46109a3a7c7a30e9d15363bf854c8ea31df42a647498ef61532398c7790a99139e3b184e68e431d7c27346cb8ec2139a245c7510915109e3a48426868f1cc41a342938e420a4a001c6cb00051b3636680028d9f1b3c0014d2b8ab2181a694c59f07cd06c62b481b098df00ec637456383e6158a5dcc36917710bf602582fc8f1f168c3c7420580960812602c04f18092f6628d8bd89a4f11441e94d2586a60d441804d23891a1342690c1310021347e0ff806e99ff080c67f4d1d80860fba68dc00f014534662cf83ea9a2f0cf468ac28b178a0a32689c03f00d52f1e1cc8bc69a2301041018cd28e271ccc38942e585ca0d52687c1ff00d53436108806a9a17167434c4d09807e055c004806a989b14946264c1d80d6001c05f42fd85fa3072178c2f103b716940ed4d0783be07741728c148c1f1474307449d893a34163b487558f621d52681c1fd19fd34065e983a298bb317427a80e1092d33d6126828c980f013c6034c9181ba13d2255c4ab1921174612a81c6848317441204cbb99ea095465d4c7d80960bf463e4ccb8aee332a67fc2ef17f933f603e84f499c701241f74cd38b4a334a2e7c5cf09e91eae2658ce28f1f013426783ec8eef186c2a6878f0f561dda67dc515096512e602183ea806307ac018859109711e1e3d587868e5f1ef4397834699ab) (ReplayFast.packedGroup 6 0x1bf676e8354819b1bf40664f818a3617dc3564f7f972e3a1a7bec3870751054602281509ef700f40354f798052323a7bbcbc1177133861cb81a48d8f145422d414d8a6605340d3405d8d8e01720eec1dd0605289e6708354942f288450b81f3144d3dd606589fc9e9f3d3c5058acb03de2b6a08fc52b023d110e237838f0c2a110a5c1cb8301a93db62828f6c9ee7147c70182c50d593dc628f8bf1049a1ab27b7c50506b63db607581849ed707a45654f69827a37827b3c00b03b13c6e34481211e353d2e2cb8f4b0d353d9604681829ec713c404a80849ec30da47394f5f86d22f0a78cc3910a5a3c646fa4f5d852a0bfa7a2c0871e893d6e0d1804503493d661b9810d0136062a7abc06b1a66007c0c54f558f5a3d4e5cb8da69ea3007403641dd8b4a011c0ee4d138b2e1a6a659ccb31a252e6e24b84f4957f14ac1c88da7025e3c62504c38d1735281e50381f103d62afa503ca0903ca281a7a7cf4f03da07ac5084f4f95a607dc5044f4d95fa2bfc3148afa9e97154c2df4f4985720d5260ec03d18393d1e0f98abe9e8b1bcc73a4f4386e606e408682cc9e8300fc0d34f3f807e055a79ec0411a893cee02081de973718547668b9b1be9073e0a481ce9d5f3abc3dc4f39851e0b5279bc5291bb53cd63c687849d73146475c4f338a5a3142798c00503b1076e0ed8c0503b2012c26b479d8f3a19ba797c35d0d493cb639a833e9e4b0d6c7924f2b82160b4a794c3291cc508e607982389e4f3bec7394f259a0239ca75dc67b1d753ac675880d0970b02345c24ba381662e8a791c35104a13c861ad8e729e3f00f402281769e3b04fc1f084d69e373a1c78ccb9b032d36667438d99032d3c5e27584f308c53c565f38e749baf13a46eb4f1389ee2efa766c52d1d99348636a80d2826f04dc6904f11807a01ba772c0a11dc93c3e0988dc89e1b05fc0bc803f00dd3c2e1c68198978b0a5c5e24f058a160da478281849de302e47784f09821a385a783c0b3071a3ad2782cbe717713c0e6f88f01834a01e47634eff8cfe0b4277ec0fb021a004277dcbd307513be628a8ebc9def2e7c1d44ef58782117a640c37519013bce1a9834d059d3bc605b80109ddf0b3c1688eed805606fa491c5df12453bae14b80109dd32f1414c855a9d4f14541e08ea7095d3b9e1b3850b1d4a2f9c3534ee58a3a064a771c08100f21172770ce5f05a93b7e07d80108dab1b5439d4edd885210ac1154edb844a09ba76cc18f1daa064276bcd4306a93b5601280a69da706440c7802518f53b465e9833e9d9f0a641aa4ecd81660662765cea105a9088e1aa82230ab53b267298c509d8f068c0d28045017d3b1601483d69d87003c0ab4ec18cb2156a68ec4231a3a106a75fc04103b13af61e0845a9d770f0425a4eb98222064a745c5191d153ade1118d6e9d6b14ac0cc4eb3870a0662758c0ad03491dbe1ae84e10ede1ee41a18eaf8e7a0ea2756c39b06a9354e0138d529b570dd46d54eab825e3aa629581969d4f13cc22d4def8bba37ba752c50b1c252f265e4850b17ce384a751c31f067d3a861a982509d3f0ae41284e9d8cc61ea274dc251043e0a2a6a5c2951a953a66081837503253a5e1ba818e8c3f023c71d461d8c3a187c2ad4e1b8a3a386a62bc38d18ad36ee1c78dba9cd31914734460f800e183a70cc57d1c31376e1c78dda9b6b14b46da4dad86c236b26e1c3731b85024e1b280929d0f14b47434da78716369a73ac3691ce933a60218ce8877b006c1de4d8b8076362a3adc5030eb513362cf84cc9b2300fc6c84dab8a3236aa74ac397190d363e1b783aa849f15ec12740db8576036a69fc57d1a7d35560178d54841f083c6c7477f809e1dfa649c02f19253a461c88b9d172e3a42749c3971c593a462968e87032e1a2409084d49d1f13ec235853e812714240494e8d8322390c0534e8b831e064403c8c129d13043c0c94e8787221aba742c1cd1909369e2948da69c330f3c28e8e1885bf14b45ce8b97032e0b7c3574e738a1239ca741c5250a7937361bc8dcc9d03148c3be411f823e065a73fc375075539f62958127032d39ee29e8e7998921aba73bc13907360bfa73ac50b030d39ce0468186936f1a444db44558042081c621424f804e093c0e1444b8896115427a40db81b6195a674c40f19d134fe0168d3e9ce3049c09488b0999b15dc6664e6f800a0faa736c21319dd1dc601d87709cd730243534e5f804e397a667c56f199d39a635483b30d79399e0178c429ccb19144c34e63828205e2730c16d00d5397e2bd824f037d335e2cb8cd69cbb08542e24e5b803a029272cc26b0181395e29681989cab142c1b486a69ca72e7c1d341c9809e0722728c737074503ce38e87388007000c0794e4f8b3616fa607cc0f0c0d152e1f8854a9c9b149c1a04e4b870a0e9a049c093030d17d62f585f50ab539262bc8577095d391e28c808109e9391627f8dac9c872fc40128e029c8305140a580109c7f12342584e3d8ce619e42ad4e3b80aa035271cc39b0a6605340d14e378aae153c3424e35884610742cc83ee9c6713fc7094e31873604e40cf4e2f8a6604ec0d04e2d8a6604ec0d14e2b873605240cf4e2989fe384c713cbfb0a79389627f8e131c472fec29f4e218dee150270fc54101a21b9637287729c3b016406a4e1b83262f8c22f4e198afa2f8c1ea8e17813a))) (q (ReplayFast.packedGroup 6 0x14247b24ebb82163aea705c5191c15303e1978c0e9e1f03e47874e4586c23912266c04d0999004e0098ac49cd713f4735493f871624fa82cc35b20b1312e2928c4b0a79417e51b83ff147941761678be30599416e1b386a4936f0d940c3497d936e25f282ccd01030d41062b990409dff02cc77f5057870a39f281fc04b175d3c2e0598f0a87db01341f64b138016001405146f78dee14fa22cc45916250bf617e84d0845308a42ea4ecb9d960f4281ed03d146e40fc51e505586ee1ab26dccdb90f8939e673c853ea0a70d3c1a482cea0a314941c38444a09f003c00480a6887f10fc527504d8a3e1ab2825c3871899412603f8354852f002414b80ff1f353ae61ba8eb8a08f100c5a650458bf23eb2821cefd031d410601483d4a07b40f45a783f716ad40fe1fa8a38a07b0ff42018b4aa07738a4418503986ba3df2746cc27079e1b242be82d28c1b147c5f880791d1913662bb84d90c1940de2b88575059d40d62b983d49ee70ddc7b9503389fa13e44d350318d2226a2817c35b06b2213a816cc0504313b2e0178eca908313fc27c8840a0570ddc71e86ac9cf7149473d50298a36116a5cdc29705322e6a813c4b1096619f41e95025960e392a811c33302162df2416c08d1059408644b80931061407e1c283a8a03b13f427f84fb10e92b6e56d8ac084470dcc111501b8cea12ca43fc4fd09fe13e443f5019933224640498868a00f0d6c1ae88889d8b2bec56881ed15b132d65aa8b6307fa28ea597cd3f059d2c962bc83ce962715e47624b0b86e632d2584c8b9200e2242583c35b06b20d7442840cb81962c1c52780c514192c1e06380c913e5290e021802100dd1bde37b8196819729cc52180cb13ed08ee293823b032d20ce047808b106528be1c28ba0943b148c29e4a1982da068a50bca1d144a28640f481f5142d289650e81f703da285a50cca1903de2c1a50eca1d144a07940f88a16944b2c940f38a2e943b2c4c58581eb1439286e5978a1b03d207d45124a1b943607bc5844b2f963228f40f38b2e9d970dcc014802d1d95405e1a9834d05a9405614b80f701c9404e02280471eb9404627e84fb1189403e6ff88c2933713f427d899a9dd73bac1aa500d8aae153c33f4eaf86ba3abc797500b8a4e0e14804c53f0dee0662803c3131161401672981989dff0e3472649c589fa13ec27c89c48683149c1c283408aff0b44329857f1dfd400e3998540935f11cc23689ae9a43348419f4ec380163b0a800c00d000a04727ffc13d03a60c127fecca11b36062a17bc2f718293fee28c81908af701140a941518af6070a05dc0bb02a13e4604d8101031502f601e8f9101793e4e0038f929ff3001c00280bc9fef008403540bb801e003405d4ec19d8213d27fac1e515893fce0f1828c9fcb380c07a8fe51c613afe0ec8ebf009605d27f3c51d02023f9a607c133181d3fc61ae830d0eb62f043d74fef825e0b8a7f6c13f007a05f2772c3791dc93a2628c837901363a227f5c08d170639ca766c38f1d993fa62998cb685630d5c1584fe7813a06327f2ce431de13f361ae86a69e37086c1af83469d0b001c007811a9393380c721811a927302b47e64935873207341c8852d1d0a3c6c18049239246273449c85e113dd248e49a85dd124524d64e489349f8f0dec1aa4bc39f8e2f0a7efc51508c63f7c2304fe38afa1a127f0c00f001a02fa7efc3c1090d30366068c8b096537be1b48dee9fbb197424a82a09e670e4479942af85220aba7cec3871f393f6e716869c9fb3003c00480a4856719841594f2786b63c9a1d1c291061a0e8a7ebcfc517ce1d6a6d6c31b1a0236b27eac12905c53f4e14d83029f972e745cb8e571bea02b47e546e38dc60cfa7e8cad715f20a9c5624fcf890a293a7e6c1210d1218443de4fcb8c2209ba0a6c39b02993f265cf8eaa9cef07343de42a986d20aa2607c29b1d090b8e1c5869105c6369a1a1c577181d0776718813903ba39da0e0c5750381096e12e8d2484af096c1a182568d0315c42df85570d013bd623e8ef485531bb45d28bc305522ee27e3c2ab17713f161b0850501de06127e1c50b01de1eea6f7cf6117ce37ba755c3891d553f062a786809f7f04c41504fbd81be0a827ddc6ed030935660178d5887470e8c5e682ae9f7315c43404fb7801200340354fb5881e134a7b5cf810d812b6e7b58ada9eff3dfc39a4a5994b228b40628a88846b0d6411a4117800a045a7d9c3771f0e1ab262dcc5b1f353ec60058005014d3ebe2968391032d3eb61bb867b0a2e1ab216fc39105bd395e1c88e569f57145423184f3096d0ef61f883bc9f53155c2df4f33874e2e7c7994fa784f61aea4e4c5e513913e961128097170d3e8e1c083a29f4312347cfc3c118191a7e2d2869e9f3b1dd43584db39bea0e442968db29f370b342bf81be98ef00f463b4f99891a14541e084ae9f2f15543034f958292050c00842e1871614b474382e1032d30ae28a8c2a9f27001405f4f91800e01aa7c7cd33003a002c051423984723202784c51d06ea3c227c6c6ed1c253e2e32985c70cfd3e2624a84f499030d641d446fb8cf632020b4c6fb0dd205a2307cdab06ea14746a6875f0c1e3b7c74b4e118cc2039c7084d998a5a0e445ce8b971b3115fe166857f05a1073e1cd81ce9d5b0a547564f87859e15ec7774f85810e2fe27c1c4f109a5) (q (ReplayFast.packedGroup 6 0x44c6289864f18f144be3278caca25b13f46e74dd19ba23a1a25acd55005612d217ecbfd05f944ae28d86ac85f30be417a8354a25301341f75091a122068a824c64f090533363548ccc9bfb32f40534609853637f20cec5590c1102ee02280bb017e06748244f359e6a179a893c00507d11b1e23d86c6a09b0df48265125865a1a720abc009000a055a83ad0751c8943661ad8c5487470d5c1d14ebd8a2a3af222ec51d08b942be1ab90ae9d3b157c74e4fd586223f5262bc52718ad1e0600f8780a1870e4c861508b8a1a43626dec3771b7915b610a908a836b15b40da4eb78be23ada1d1c381074508e61c182389d972c94765504386ea410a512c30b1449448e14e865ea2430414772511f88ee23f288ec4fd1215446e24884b085870b0c29e507b97220a227f7c2911fdd0ac6186829105612e861ad83850a4e41ec1d480c71741388e2928e22a23313fc5c4511786c239ca5c2cb851e4144561cc8308989b11dc626511382e21352302c6610c0944462408c789b4b1a1c2868da49eef149c62843a79eee0e9a680c35b1a023dba302c0e70c09443e29286b0a14b147c852510d89fa416a878c5271e153af623e8ebc9b7f105425a4bc38d6218ac29f4ac18a1e36fa171c12105c50aa63768ba505522f0c5604fc385223f0a5e0c3870eb62f046dc4e518a56049c8784347868e39426d6c3611b592e665cc80d4a2173f2c39a4a2f945e0cfa853d0a7159d358633d8d60a21311dc4955107890a121c2098462902f11dc40b5105902e11ac404510388ee232a052c00b000a0292880ce53032d35be1ce8c86844f089c6b750ff88e6150287ec127047543ee2b88c009c2f0dbc2898d951c2e063a87cc52321c9385e83990ed1d29373e1ae8dcf0751043e1be851f021e385a368c52509f21b443ad4d059a0a128287bc35b17a6423236ac6d501a943d61ab850b1b5943ce2988c871756068a878c38502d305a40cb4bcb8dda2e947af8bcb0d4935ce1c38e7a8f3f165c32d855a8e0735cc32887030f3e1a4a31bc2150c6d43be0338061002143b603c8025175543ae0d2834903213b467688e12a1d31444298837d031e36547218c87034601e45d550e780920fa22e6c5cd0b3e156a872c4f90a7911761e2809d08b933d62978d22805300a422c83d70afa1ab2320c64119e91a9e27e85250d4d1d5e2818756a1c7008c1e843039a8a0c0c0ec4fa3861a3e8a870cda309a5322e3418c8b09613cce18a8f328c0f15bc31f8606a1bf142c82c50dd8b2e1a6286dc01f007e05b40364efb870a0d6c27f8efb030d42be18d90aea1b312342574ecd98662e7c76650d788ee111286ac353069a0b3211bc1ab046d434e3f288ef063623da868c4591fc61ab2658c0091961433e1948d66a19b12fc5744ddd86ae3772865c39b02720ca46b650c9870e1494858c4fd2161431e82286c0a18b11dc2a04d359a6a1da26dcc3571b7142865ce8b9716fe42846ef4db986360e9a64fc35d193d11c629284711b72376a846c35b211938861c88e211cf942ee1c990baa1870c9461a50c18a4a376a85fc38f189942f6292909a9edb0d947b650bb864a35b285cc3911cf91dc657f8ae914ea1dc45684f8d9f1a1da285bc5251b7542d660490848d4f1b44353443b887610e45294af5870a32023a3c383075110fe56f843f15e9072e0e58746a1670e141ad83a8a1630d7462a50afa0ae2e7c725507b89fe0d6c83d50ad852a3e6a855c6d720ad0b0e16183a6a15303bc550477989fe1de2853c1e7158942961be81929ba70d746e94bd397a60612851c295064a0e4c17f50a182421a2426b4acb940e2b2a84fc769174a1d6a84ec46d0889426e236853ea13314946ef50978a5e134284ac52f09a536061cb8d80a1270e74716509189d2063a523c4bf148d00e62c7803898c7006c63146f78a4e0e2437b4be797ce3d7a847c39d034542361c383a6887b10f45724be797ce395278ac0871e2a3952845c4191ae142262a785550c11421e0b88f3e9b7b19ec6de508586ce177c27e86a69fb736dc7ed4e618aee1aa46464bd197a222426e5c4b11b9612ca5e8c5ad11b507de0fb88fe8f370da45e88e548f1b102c5ef4781807e3982362c5dd0bbe2492311c78d0c35158631187810ac119be33786c50f353a762e486290bd1072e38981ca8f0f1e1c74e85e6833714b40cd508384ee030a840c54f0d3141fe6bc847b1af941f6020820300dd39ae2be86048b5f11ac2ee8e6a8ac315841fa85ae83170dbc0c542b985723622626c615189941ee1c28527088941e61b385df1cd541de39d87330ef941d65fd8e80a0e714c41cb81a298c715b463143bf877e1e2a838c42908c141be01e806ca0db09146aa45c1883208542e04b43958a2d0c552c2ab15492b2e5608acb03ce282a0dac01b036938061c385291c0240e2835cdb91bbd288e0f28a229893149c29f8c491d0d28a627984ed095d287e2978dc08e831d0450f8a3103ca28a23a0c74103e207ac5864741962a079c59343bf8e820efa834c5251cf1392628a84ae98c7318c1df4117801a045a473c5e111cd2ea60928389047518162868ba88b9f39242e78604a0cf3d7c66381969fab0a447ea4dbd852a0ca46de50658b320f9a6b7c5ed1add1d5e3ad866b0ead418e1b08184a0c30e3c73d47a18f421a4a7b8c73d067d3d961bd8f708a13) (ReplayFast.packedGroup 6 0xe1c1c7893e89c703b42714e899ab235a425746e58a821b9406a4e4798e62e1a67ecedf20992eae1ab8fa2828b04fc86e412b812a04aa08ac13f09a6010c0bb40fd81fa2e440a2899f175636ac26d8b91022a1d9c5ce90f1103225245d48bc713152eae1c88b91022a1dcc39e8baa98670a6c7e34bab92d236e440c451989f626620a2c0fd172205145df84eb09d20454748876689b713e427d89c2828b03f44cf8391172214dc08a87670ee62e7439e90f107521b0413a83571279045689c89be81fb233461981451c7214cc5c88379091a14646d580fd1d1233f4723818f022a2eac02484f509b6202621785590aaa1a6a0a2c99f0a6630cc5c88809028a3d6488c89e117e2021c04a8e41034202b489b8e1ea23344dc4e4c35d09fa41420a2c533223205144b84809933e30cc29b86bf1c863bc440449c5a09a17e436041459c062fc472189c90d9e0254778814490130a8c2998b911012380c5f889c90d9e02540a2c145230920264e28357070e14948c3880906360b0a8c3c35708da4142778c533073a06940d181451de1461605f81a0a30711b44ca4c338a6e30cc31386c0a17b13e427d88be98672e448c188b911b6230c23684fb217a1dcc39e8c3304ea2292619cc3320a2237c1ab8e051159460e1bc83ab172238b41bf9119226e275427c899f230625a470289e0a30714941ab8444a26f11b44df51198a6e1a8c35f511588da22f2874c8d10cd622b286ec13500213d1609a80f502f1382600890ef1c1133f67448cfc9deb368c65b46d78a4e1b5c8784d89853a43720cec0db1b1241342a9819c9c1f015447f4c478ab2155434c46cf801a001408d468d988e05aa127ce0f049e4132336c2950a9b075488a44a388f60f0420e43a389464132170c1d30f790b7e1ce90e8835f3bd475e913716263d120d6c35918a903c61ab838707521cd45cb8e87173a3ebc39b872501e219b40d783a28257026c00840f1972e37d42c5868d025606b42a680f10d9d06b61af8b971bea162c5ce868d05be0b8409582ad035a06bc3a850d5870e446276fc5ff0bde156a0e7c327036e0a5475690d5039e3d0c1108ede8d3f0bec32d869ea30315946724f63873a087c1bc8d1b2122455477881371ec60692848c13101ea42420c3c361030d34ae2a98d2aa2ff143c8bec54509e945ee01f815aa2e3008c0bf4f9186923c02251c6610945346e1bc8f9099cb346c672505b813a2fe25f2cbe50eb51d4636687508ebb13f429f875d09c1178e6ac84628bb308f412183548317040404d818a8a0f14b41c2905b0a0e0d746e78eaf0752178c2ec8735172e45c46ef51798ca21dda8bbc4810d0d346e3c48730887f346c0a9443b887610fa6ebc413095d17ee2fd80a11bad45d620d85a31a3945ce2fd80a11de93e567788fa49b5b0e0c6d6475f97f21d7c07e80971f2a45522d7c3630b5d3b2618a8ec8a2e337d43288efb8b161dda5d0cba11df545be5cb8e870d122e747d78121060a074c6cc829b0139077614a81dc9adf3e940084723a17640fc86144b58e463a1a0dec39d1ade068c0988ef0837706ec0de84b4926b0a5419389348f3b1e7481c516d878a38d28b5c51b08c145a61ad812f0a5644028b3c3831e4d456604380e72149455e1cb853322b236025e6cfe7012e027409b9156834f14cc72081a685632f341584dd19902374439a516188a2453a8aec51f08c213d424a809c9c330df48b08e1922ba42928b2c13f17e2027604b809d0021458e2b8856f209943ae1d583491c5916ce23e85b29e3f01e40bb8f1f003a004267ec533091a14640d090eb19fa390212cc21b04b145860168be31baa41328afc2a515b1457622c904ca2b714cc6c0839717e2380c8acd0ed0345455e78f819ea2ab0e74778819e9ba337448a9c1cd051945462568ae0a29f0df428f8029214a00b469f83d70af241328a6c50f08fe15228a5c4290ab518165d286ed1ebe18145dc51498a5e32da8a3cc1100220f34258514587ce0fa42a7800507a5450e26985a305ad314e2a8842e85b30b646295127a24e0f4278accad1e0b144435e4e3f879238fa753c2130422108a629c69d0d222c0a514c3c11e0a19847538a290bae3c5462951418bae413289fc4811959445e1ae8e4aa0b7141c2ee8dce9833143c60c4f45885630420b5c055063a05aa770c36b18d9251e4a380b3119538ee330905a9c1715043728e3a9bb33eb433d8ee09b0b0a546ec82d5064e36121a3c38704360d641a347638ec6434a2dad13917f6445a2d9c3c10a2a041470591370b66124424785f5012e43bc2da84229e0b14547828bb901ce1edc7a285b28fef17b42ad44e38eb61d5c3db84e30e6643923c9c56d141d18ce31987931be90c463fb8311062a256a3fbc7f7061a201221ec5110d5910ee21e843a98e30794638513d889e2c9289dcb8d0a7d44e627d90bc8c1b0df4306512d86b24142038c15700e13fee169820f02fd04560088115023602547fd4c6f805607023ddc2910f752f8610f826e97870d3c5f0479d8e761ccc39a8b97070e149427e8bc32259072e01d81cb18dd0aae155879d036544de75e84f31f3d44d61ab905084b30e3c12c51338a2632b250cd05314320b4a525cc51173e2dea21dc43b149510f621f843b087931361c78c4c9ba32e5c5ce852d1ba2065a83cc47720f1302627e8c090eb5)))) (q (q (ReplayFast.packedGroup 6 0x1fb407e81a7011e2554272c4fb09c9069e07e814f121d03f607e87ed034e053c27d8525217e14fc3b48ba50dae33842998f6709f614fc3b686e1011e20fa0d3c1a7129120b6047882c834f053c3f68dff01fa0e5c71c864b0506193c0d38ceb11fd37fe27d86d7113637fc4674ce191ba138444e4c2f91be138444f48278bba25522e9c5d3085d1fc63f884e1104d22862ee85e11141214e8e584d0907f03440568ce08fdb11b441f47cf8f9e024c3f6483f81fa13ec41f915b1e6120fe0a780fd10a613ec292853f0eda1b843b486ed029e24344968e1301aa1f3c1418055107d24360468c2e90a713ec292853f0ed224343768852921b1da437684fb217e21e4049892a90a7214c049890c8ba7174c1aa4d358a2e38fa0b0c1611a691ec601687b09bb331cc8dc41cf86f2073a1c4c38922d101c60b88070858f0ddc6ec41c98392076a127c2c71e91009e013824e9d3f0dcc74f4593826a45920e5c59303951d8e1d087629dc30e4c77042d989760b62363c3c10d8d45ae0a789d8a20f00f469942a986d20aa23c3c5650f0d0e9e1ad83a6a2030e1488050a18a4a4282395c1f30e5542ae29590aa864707cc19150a786f617e435641ad89f206b27fac4fd06ba0b0a07ec0fd137d3f3604280109d4313fc1ad82c281fb11b407e47518bba3f321ddc35b1702058472543b987760ee43a84b7b96f622c24bdc97b09c224523a6c2d50bae3a82272c75d09c21794272874c901713ec27c880a81fb26fc4cf8ff509f644b407e890e9feb13ec07e899f0a4a14fc3b9873d125a3e0e1c18c809ecf42fc4954f5b8ed21bb480c4df9924a44e43b9873d0fe62dec48b4d45a25a24b2114c42d045133c677e90a499db070c0158027214912de33d84b6834f37e40d34ceb8766471a0e4c1c905e20bbc26b4c7d80460f5a0d3c14d1ece069a539c0b314e531960598948987f475c26b4bf5a36e2522552d0a714191e4e1c98c3a8d9b02c405786cc8c770a9c552414f81fa09cc0a742cb83aa47620a7c0fd050203f40a791df0c76477429b86bb11fe3a4c06084851fea2f641d9879302fa05e420780610596135c6a28ad28f2712140a0813f026a076c7238067187d0c1e608817e829f03f4140863b23be477407e853707660ebc632814f018230742998f5b1c72076461f86ba829f12141d783b31b0233b406186bb1d6e1e4c0e4814f060e01046a284d6860f2f6426b85a519e20c1a0a7c1c90c06053c63e809f078a3c5c6758bf48f2712145ec8c3f08321e4c5698005007e3d746b44ced87661aec0ed84850c0630fc20a840f083232cc56982451e2e3e0c5fa4c3f890a146c5ec860315963d3c1228c3f220e33c4676479388323fdc56941eb95b22b448dd81eb0f253fd628d8bd90c0610342098cf11e3a33b426b8463026a467a780ce370b7d18ee8ee80fd0a6e18ec0608533072e3a4c60e8ec71e0238e40408df907660a047fa91c11596150c123916b0d753fd688f8af0998f058c55d463ba3ba03f46328cc70c7532e62748cb8998f11dc07e828113b918ee5398d8107660a0456b8947198e18ec8ed8af68c77168431d4cc78196283412291be98cb477447f4183998e060a567c421083a15cc632463ba38e18ec5678ff515ad171e2a985c69e63252436b88cc834f053479881a6a3bf03f429b8281090e26c457851dd84fa03f28edc6151291476634b8304a3af124c34d51d5891a47448e7806ca3a7088404247b18f622f8c35651d18046007c25851cf807e010c6e051cd89fa13fc4444d3f892634fa8e5cc7d09a53d1e23689608c13307c6d18304828f051c3044d3f8d2a448a591cc8b09651a8623b89dc89ab0d547ee86a109a9288e0bf8d3f083d07c656281f1145a079c59141f183e2288a569cadb15a607b47a34ad39592079456951c99aea13428e3caf315ae07b456751c582b2283a8e1cad9141e07ac5684d3d8a9e34f23becb9d0ece1df28e0cad7141a07ac56751bf83e22b128decaa11602126c57051bb95f607b4568481389fa13ec4094fdd9fba0d528dcc011025602126c1c36d047a360a8dbc0b311991a36076868d0a75394e1c28e5321e103f607e899e9ac3145c6b051b5890a2bc28d9c41b004610820a7c14f028e391a8d8c5a30b2e1082765c3cf0afa3b2a8d7c48d09a2013465b485590aa2e8445240fd81fa41de1c3835b0752149483b51ad8b32135a85bc477216d46ae28d902a90df11b44374fd793aa3f5c4f040fd81fa21ea8d4c64f15e1469e27f91a589f221da8d1cba110f543a687488dea34313f427f886a90cf13fc27c8866a33f027c72350f781de43da8cec5370d7d41ae292906aa33714dc3605143827614cc8a18caa936311cc23b89b0a33313fc27d887293773f5c4dd519780461ec28cac023005a05da7e1c30d1f85391e72380990021464e0628a50a323108420e857307ad463e2a1853ea31b0de4008812b0202064a8c5c54f07ad46260228c1aa30f0de40c750098a4e40222f7c5ef1af6413288cc081085d0c4688c831112f144661889118a30b053c0a38010a2331ff418d895692b7256c4d6866b1349265e23b846d132d35962758d64a1bb153c2cb83d7083d3a7e1a98e9e8c030a5418445f18c0217c42ad4307860e107a723ce470021178e6e385e29eb30e1c6dc41c18382356420f4c218c062f646108250927f) (q (ReplayFast.packedGroup 6 0x220211cc61513b9026e4a48969047245ac6f18445013517e623b8878888b38141c18444813708e46f183a10a6e1b041c18b8b0136028647688188137147c85386790ce641142fc809b06ee0284772827f01f63a7c610864b0c9e0d4463985fb1c36088c1f18421183a3d025c5d16b088b148c672887a8473378c11c8e051d060e0c817913723322e2c2228d611e853a0e6f182391c0a0ddc81787470e761ccc5c5867b1d763e044d885408473378c8108239125a3e0c39d87331d0613e44ea42399f5a3ae42eb8087047224b2810d031004e27642918383204140c61d085371ed62e2e8d38b8b10f53dae1bb867b1ed5408647687f310220d6427d909c9fa73e4c63d4fcf8dda3e344968ea510f53e3649d8e33111106b649d81ad13d13e1e23688109eff20a41c589909ecf21ec7b3916b0a460d6c27f838318a93d9e27f8b8b971624b27a4c73321f13d0e29189d899cb13fc86c43818b923392161c52307020d7427e831505853cc628a914694fb07bc53e4d1f82663f4a5a3c45f18720f2c8a54b1587662c52598c34b1a3d2c9e1a580e496370024002815a961b2c9c58681f303ca2cc2586cb1b03da2c32593cb47162a07a45934ec9a0be28ea758c02d07a53a3e02681529cef0c0c17f4e3f82fa0b140bb4e39809605f26e4c6d91f0103e614d80f91b91388e7bf908c9c27422469b4e11864a0a5481b85bf1c9e165c8614dff9de609ba6f3c67b1f310c2611381d51c7909b61aa826d061108d62fe91aa81e7086c7c180f3046933b61be851f1bce33b26fcd1431c5d34d60088c111a6937ce3548f8696fb0ccc5be4dc381ee37ca319c6150c65205634887fc837306e4008444388de110a3fdc7fb0d2220526ddc50d09652f2e1b48bca9a970c4c3fe4d458a162e22678c34d044a3b62356c30d05220d1a26ec7751bbd110e6dd84dd088517fe1bd85ff0ae21ab2675c33d02ca0cea670c2d90ff930ce10f839918653256211859908391d8e3b188048ad70e146e742ab8ad60aaa318c5df210a325411b438b8a4a0e2c348863109be39ea4b3c5170cf63eca318cda7025218c2476c143137d23ae14188908137001c002809b19e11bee1928d46858f09cc06041cf852a044475c86fb064e0b1a0dbc22502c9052614a8327036e0b347088dc28287009c67088ed12ce050c27d846d1a89050e89c87730e7a3a8c27d846d13b241ac34881430292250413888f2829313ec23689d920d61a44626898f04fe23ca0a1d1390ee61cf475189d909f611b48558143178e22940e788ea828744e43b9873d09f611b48358689189a0cfc18581432352236a0a1c2951e860dd46a58143029231cc756496799c2259c89c87690dda3c8427d846d225a21224b3cce122721da43768f210ee61cf4751893d04fe210a149c2930e9124f61d0919a91db338427d846d227244b43b9873d1eb224446fc8ce122721dcc39e8f59127a09c419f831f11d924f689c87730e7a3d6449e91390ee61cf47ac84fb189a259a21ac087086a33aa6fcc46d2351378e1d0919c99c333844cf4d859846046a670c53708da46d435a8ce08c631a443184ce199c211b44f085250eba24b2670c53705021aea636c02713b131468188978985f390c6418e0296f70e4487e466f8d1e19ba40dcda7116120061c690fc8f431cd464047878ca21e1c3d0461f870a3b220b0c35b09fe149c1c2853d0586058411d44e588ee3892013c027137d03f67c68540804f11b45bd84fb225a2dec07e8027029e200430f808f22b6139440d4b7b829e03f43f9461f89f6388c3e740fd88da30bc27d80fd225a053c6fc40fd8c3e150c5bd80fd004e456c4cf40fd8c3e053c29b80a901fa023c7e740fd829e03f4013839d109e44e43b686e10a6602347584b7b9116187e2368b7b004e03f4628915b09f6053c48c85250a7e1db4370861f04f223da628c14f18a214943ae827b1359314613d891896f7053c07e84fb04f62dea617ce39004d2dee7119018804f009c40c490fa20a14fa46ec46d0eb9227644e85e511b90eee1c38c80804f009c1dd890f11990eee1dd88cc8ef7073410c43bb804e14dc36080270ef611b43b380fd0a6e0eec44ac767173a149c628898a911714dc35d477b88da009c0a78537015212144868a4e87772e5c74386891bea18445ce8e57015a3ebc090836f04ee1ef40ea81d31eae1dec2428ad702c62832013cde30776053c07e87690eda1dcc5d286e10e7a009c6c28c2f0a3e0df45f88ed900f6222c5bd88b8911711b40b288950c3e09e4670888a912b225444b402788da36141dd84fb004e37fa0b2c39918d9009e0a78767173a149c62880fd004e053c6a28974804f2e5c74386891bea18445ce8faf02422fc41be851f1db201ec3068e7705ca05946b3864b004e328c47f4dff8a6e361435f43bb8776378e5c684fb21350eee0a780fd0ed21bb41dd827b20423c8441b43bb81fa378c3b486ed0ee61cf43b38b9d16fe0eec13c833f063e210a6f1cd850ed21bb40a790189b0b09ec07e4ceb9bc64292670c33f063622b244acf59112933164d084e3133917ce1be8399052a0d541128cc50a3e07540e9902b1c7a33c477e85f31b0932764b884e11225315e869831d19392fee44881ab113d243e2938e8f13b9221e7c48010907f178444347ed98ae24b20d3d0e517f63db207ec9bf08da) (ReplayFast.packedGroup 6 0x1a5c76b44458d4211122eccecf044e1762092d103024a11dc4c745e789fe13ec3e645879f761da22c2c3fb16ad15a65208a03097e28e21b2d0371ddd028e051836511da193c7c38af08abf1f3c40844b7957612fc5aa406b808201aa1e6cf6b0d7d0d9629b84310146189c151811f04a609ec325863d0c8a2bec57f8afd0b0e157c2e486bf0c361a8c79a418586ca13fc0c24261852a0dac60a90a284b716dc2dd855a8293147c62e904c8147028c29b81138a8646d2051c5370d8214dc151811f073a0dac0a480a3016e02e412f83b304e609dc77581a30c1e13bc27486bb04b6044c1e684b684b702b4151811f0d422bc42a085690ed21bb41df4149829212ec151811f073a028c05b80b904be0dac7758ee102ad028e151811f04ee028a0f5cb53097e2ada051c0a30d422bc2051c3b3192e052425d85370546047c243827306d60fc405182951c223b8460a8ec504c2096c605877081470fc453a8d090146183c5fc804b009a11440f5841f1a721dc2051cd09141e3b0c0ab80a3232505a6151827b023d0526151811f02d209ec63689d922d605a40a4836b09161a842a08fcf0ed105260b4916b0b0a0dac245814915e117668d585fd0ab516162c28d8102d1161629b84871bce05a48b5846706d6122c151811f0a821da437680ad04ee0efc1d9856984ca07aa2b3cc3f09a511162a087690dda20644ea887b1eda24b21dfc84110860efc3f186190fbd0efe1df80eb12010efe421818506ca2392166c225170d05a64ec919b0a6e05a435f41fb8ace17241df85e682d30a8c08f8533073a069405b873f1de2009c1bb8f810546047c33c86730c3a089c71e85850bee1a8c31380090862094c57e8aff0b9205a42f386230f0905a62b3856915c230b456341498a4a17e208fc11f029204444a4809b059a07ec35a87db088a1d9c0b441fb8fb611143b390f91d0217643e981cf03f51766504881c89bf1fc44074445973a3c1a166c09b0222047c3ed8abf0ff905a60b48a1c83f7205c291853f02d313f4414411f822205244a4809b06d612ec466838d024e200426f811f0d1211141c98295064a05a485d90c319620b342ec81fb1f351116466880109fa111435a8f7e888b185c6d5838d1cfa1bfc3e2880109fe12ec2224617871a39f437f87c5100213e479b89e68587421446d41499032466c08889490136222c30b83830292200473e84fd173a1cd47c18ea3223a0b0c6d5827f10a10b0e13f87ec8293222c30b83830a4605246d58b8b143a1dcc39e8ea3126642c413f88928293222c30b838311da148c3ae8a1d0ed21dcc37687550e7a3a8c4998b91029242c4469414986e63dbc41c882b0586052441749339116266c30bc8b91002185c8d0488b91da0ddc7c0867b11162e4446691a71001222e47683771f0219ec44583831266200473e84f9173a1cd47c18930926723b41bb8f810cf6222c4cd873b0e6643e4468488b91722004403c4f91349200e40187e920f2201a3f6c38d1cfa2e743b38735100243e427e90331f0624ca3becabf0ff11be644b88b71eda20c20b4c0e7071a148c25d8801024e137c0b4811f06161a246b6903f186904464ec81111292026c0a787ed119904460888949184226fc6a6887b0daf149c3be90f08223308462689490136222c4a48de3004e1ad40a785271e161be45ce86ed0ece1b5c27e90ff1f1a26d40888fa08daf149c78586f9174a1bb40138515091a1ad40a786d708e637c40888f8d179621ea6f8c48d1f4233ec4da8e3b1239378e4a486b514e7275c77f488b9116009c29b80c11bc6379c4d8848714e5378e77f84f91412274a6a4d0ed02f9232e30a88ca99cb23b44064c9f89f6327a429cc0510a5327e23686d6993b11cc36b48518fea05844284c4d933e30844a4916b0a4e25ec4964c21813623325c5c4fd09fe20e241ac4ff09f220d24d3c4f911a1208647688208fb323b43ec475d89fa13e4469446b88d61d720d3c91b100e269c0d3886a93af13f427c89d693370e0c640889e92f70d645d1453b88e614ea4b9c32902821a5c18285a709ad1e1e2ed878686070c0c851494f89fa327a04dc09b129124a62ab8fc084b3185412c4877974a32744b142a18cba0a8204dc09b12d11de67c9906e8e6324547b689768c3311dc3bc45f9a21238a42fc41dd90ee38a449440a19abe2b2a04dc0a1013618644cf8e9313b213fc62682d913ba0e5c198828303ba262a30cc7310c311d2633d8fad048e3caa398c87b072e2efc2748f028c3321a40818e9709d22ed47028d4d133614941c78619029e460c6288e788c33040c74b84e9176a38146a68df10a4a266c8c18fd31c5e276429c87670ed22e5c5d28da712f625ca1c5c69110c50286050809b0716267a30bc4fd09f236ac4d3438b87162062245c181004d0e2e1b588ed10f6183c0c0848b13b20e2c4c5448b872e0c948098e2a8323430444241818a3a32948ab81908143028404d823903021ad44cf418188620e3c31384ff1896418430b8619171645ac0c044278e921cc424584271a91060629284ff0a7a1da45d286ed030238a47c683690d4a19444a74b8b89fe0e3c62586190c2e418434585250c4e38a44f0894f8a4a13fc29e8769174a312c1b486a723021a9211cc38f09fe08e4625488188e6389243cc94f05b225022fdc0930fdd1116860898f1b4e))) (q (ReplayFast.packedGroup 6 0x44e0b480930a6e069c4cf8d4d04f6044a0d3c9e1035a069c496852720f209ec4ee41ad82d2049445c88df113e20dc71986f50f7209ec16141a7933e05a60d38dab02d20e14293894f0359069e8d18125020720dc86a889e81ef20b441988988013024c0048331133e024c0818e052346024c07b81031ac2381400483310616049441a83088207024c004832906620c2c09282bb02062efc6a6817709ee048416281a712f2460c37b41a78a4e44041ae81a6858b230c46f88b90ede227a15dc2bb01260024198830b133e149c583902522021cdc09086ed02ee039c5c0887a8577024c00483310616049415d4169824a233207bc009024a05a407b42bb906e13fc18441698126381419889d906520c2c0b48e651f5905a629181690576219c29e8767173a3aac4bc42bb8a460e1415d833f1d421cec7a4886082d320d429e87730e7a0cfc16240f7812600241988329061604944ec88ff01ee36ac8e6830902d2267a184c83711723b4444f42c5a076225a15dceab173a3cb2117c12f220105a619f8fc9131503de4ec89d70a4603dc29e87670ee62e7439e8eab02d225e207bc75d0a7a1dcc39e81691171002609280930a6e05f40bf80f7020e23fc117837703ae002409f861703be153c2cd8eed19450a4e43d8ba1133d08d65fe81df0b361082117cfa70d7d075e14a8f69036e370a050cc011ddd00260ad8009009602820e7cb13019505a60b4833e8013328c7a7804b02b6077c0048d6282eb02a4065416996120c4c4a78990824b0e740498125052a04e486583291ed232140ea8e2d176a38c427780b71b8605d40729155004233e41694125873a024c716812482c313e487c8489093904964ec80fb85b2262a049c0930546047c13a80930546047c051c53704e61b02049c0fb0a4a04944768093102614f43b486ed1b5623b42af4093812604940e781d6812703ec05181251b56024a092c12501f623b4151811f04a6028c313816102d220140eb880b070e1f6c11785f3189639ec7268939047508be01383cd09f61fec73d41d781f6149447685e70a7a1da4376855e81f703ec40c416182c21f6c292853d0ed20e445d28c4b1cf6162c41487f306ce1a9c35285db0aca45e20b0c4fd09f2207a07dc3bb01f6253c0b041a786b224ea0b0c0fb077605a409282a3023e05841ba8dab08ca069c27c838513d224c47c0835905760b14799898d073236643d041a782d20a8c08f83bb01f6058423283850a4e2ea429e8d73068208ec3b98689015a048439e8fa51dfa0c2457a891682c3058429b81a7234e3dac44441a782c2149c29e87730e7a0e14640884e81f70eec29380fb09fa14f43b48ba50ece2e745d481690862049431382a3023e0e445bd8c4b1cf63ebc72b86890b16048409180ad034e36ac2328fa51dfa0c2448a897706ce44343c386a6834f2e9437682a310d2075c48c40fb877605a40d38dab100e2ea407d41a782d2069c27f8868834f0eec5d48b7b034d075e1498e75045e39520d3c3bb02d20494151811f034e0dd46d5846501f613e4819897713463e040eb85f307320a5433982c5046a3b5a07dc46501f63c241c882a3023e08ec7268e7b024202b43448fa5002225d4184c39903a618020d3c3bb0a4e05a429b81a71ed6246c714886a834f0eec1c8852702d20494151811f034e219c2fb853d0476312c73d87690242184434486ed044e0c2433691aa87770eec0b480a3219222e21ddc0a3088a36ac4d38525014605a429e87730e7a22e41dd889e888b05a40518537088a3dac46f44458a4a20d429e87690dda1be441b8f6f11a10a4e2c58ba5177219445d283691caa2ee439785650b920a4a0b4c16902490f3647680270efa33921dfcb9f15e9061642e818512290c26398885c824b028c092830911da204c1e68523077e1da43b98ba50e7a1114224880309be2bd43fa87510fd51126092830911da204c05183cd077e1da45d28767173a11147558449052a0a8c08f8399064a3662224c7f90fce13843ff44458fae1f7427087d4879b23b401387d9101a20843f788230a4e11aa1dfc523121d0c268cd8377024a009c05182a3023e09dc1848295064a259c7708261044a32c462d80a717e10c2663688ed19c1024e47685e70a4a14f447687670ed22e5c3768093061220547434309804e33942fd87d081271f5c3e480930fa908d634b8c3483ef2ff479d85a509ad075e2a7855104690526635857a824b14dc35d8125079a0a8c08f827701460ecc4b382950292075c4ec41498a6e1aec151811f079a09dc6f38487136201cc2e28ad715e607dc5064125a3360c2419282950146049429b853506d60a8c08f86bb04ee38446f98ad904c230548dd8cb118b6052488f8bf908922bc2184c12513b2028c0ebc155156639c467041cb84ca074c6b741258546047c13b80a30a6e1aec1d9851b024a02b4132826b1ff2089c7bd85f91596447c2a087690dda0efc7c28e1e824b14dc35d851b07660a8c08f82770146094c2228f091f4a2fe4821808703960c2409241cb872a0dac133825d03ae1762092c60f00a632cc039804307e21b9440b911f024a2abc5568ab1062e072a307c60f223e185e0508f4e8c1f15048e18767173a22344788f770fc117e662181bf0a9e40aa184c51b04ee0a547d986790ce617e413383088bf30a541ca836b2186) (q (ReplayFast.packedGroup 6 0x48439d873306b22e8c099851d0156000c4ea89e1129213e429d822f06fa3e9486b89b308ce277478e845d0bee45745f88011205213bc07a80e5053e43420fccaf50e761ccc4ec81f9218a1504239824193ba16cc4d941f995ea1cec39990f90e6a2e747558527070a06640568b7f02421ce438a8b9706b22e8c84c910f218a15044b6894d13ce26343448611019209e43de8901038a06ac18c81f88477427c87c422f89f244ea10dc30f055d074605588de826707444cf40f9826603e20eec2791121074643d8ba1035f02ac46641ad8156227a0cfc30d045d06760558836830f2f4445d41519922047209ccc3114c1049609c8fbe8173145427a842b1e6102ae05c8187024a02e44ec8533027632dc87580ab02a20674236918310de4354490419da03a1a24292853f20d63d6a0a8c125017227640a880ab824a02e4001853713b238bc0ce80ab091a14cc09d84d32286012405f819f1f3210ac03c83431fbd067e0ce848d0a6604ec26985152286012405f83c108fa3b8a0cec48d0a6604ec269839d18b2450c02480b7033902ae24685330276134c65b85a3185610a436c8f991c92450c22580ab069244aa0c3ce9313b10546299813b196e123426985170f5605440a680f9228601240408d3482a314cc09d8cb7091a134c28b87ab0b461a6c2ac842f010238ba05cc0b9024a33cc1d5834b1e1e0d24082819f017204946c7818702a206120c3c1250172363c6f2818719e60eac1a58f0f0692041489b81ad033f04e40cf41ad800606b44cf912d01e6272427d8982835b3d1c4ac912d139213ec4b2419f9e3e067a0d4c291061a0b8a0c3c12501720eac1a58f0f19e60d240828bcc82a3246407989168173054405c913682a3061c0a880b90006244c2da8924830f213c0a8c5231c4a21ea05cc0b9024a05440d4818708ce11cc0d6892f0bee06bc48f41ad945224720c3c1a909fe054405c8523024a000c29f87670ed22e5c3768ba5035a07441b09063030e039c0438da703ba395435285d7122e19841968fab19260aa20eec6b51275074605c81ad04f6026a0d6c1a909fe0544001891306c2414448c41a9909e054605c8523024a054435a887b1c4a119c23989e1145226ca0a8c0b9024a0544233847310f643544c981af145217dc4d641518a4638944348387190203ee801873a8173049429b80b91bca363c36140b9817202a429b84850a8621ec1d68a4e8173049405c8d8f03520a2205cd19b072e0494001853701f604e45da8e31065a13c405c828701363e4c6478fdf02a21aec12083710bfa17b41aa8c3b0ab61aa40e883050f3e0864034848713623f4205cc139176a38c407c84ef017202dc798419d98223e7a092c12513a906460d4839d1c06147c7f2837d01ea3b6411283550cae0642092c1ad033a04940ee809a824b04940d6860d1c5e276471891370a4a13e429c8767172e069e6d3898a833b06b40ce81a703bb44dc2928c0913c1069e29284f900063d1c29c88770ed10676092909313b212240d6852509f2000c7018e43229e06740d387530eaa04840b687590ed2130429c83d908ce10744d741ad835a04940d4809b0da227820d6c125035a2764749899f024a06b44ec8e2d06fe38bc7f38bf1012e04dc70180f5013a06a404d835700923fb426b830b0d121dd484c41ad9c06039c0d481ad133e1ad435084890a4a13e429c87690eaa1284330904d0bae252485b89dc835b06a404d852509f20e1c1ab8c5483533f9c0d381311f2a04da0d3c39d22aa068c07a909109de2c9a0cec39d1c06147c7f2837d01ce3b6425082250cc20d540c8d04d0c8a06720c2c00312250496092852503b9049643d8125030a3f14376876921f22764749899e830b14940018e291221049683b887a82230cbc70640f39b4e2e4c5d540d78006216a05ac477216902466a185d48067041c033817e8013069c425400381ae024400182a30012044404d8033106e148c71440338546000c01940919cfe024a001c09301ae39fc00191cd0359000e001809301ae39fc0c88fad0bae19ec1bb800912920e3408584ff10d2213c10d8f8306b203cc39a872f03523ce2001c2a30126035c73f81911b7a00244a4838d09320444291815d1c9a14f411d80b50ece1da43b9812f173a1bb439e81251f0621740c289b70122000a092c09301ae39fc6de81251089064e8178ba283230a8c04980d70d6a363c004894902223bfc27f8f070dfe1f140c840d78546024c004809b0222148c06b8193052620dc6a6889f11be237446142938126064c0d68f1310fd06b60048eff1291064e15180090136064c06b80931c0a20da0c9c0d7012638148d282a30012044406b80931c0a064c4a485230a7a1dcc39e81ad1f0621920d6c0d70126381442441a792f6219a0c9c00901ae024c70291a7054604444a4838d03260e4c14a80930662148c29e8d990ecd064e8d3823b025e218a06bc2a30012044429180d7024b002436b894881af38a415180338012026c44f40038332065c01980d70005044e1df8196820702740c940098226024c702892d024a233408182790011040e43d8ba1034e040c43441a782d2040c4d541698a4e1392081c2770013024c0898e050012149c081827b125a21ec3508e2482070a4c004c00900a6049444f88370206022c71988b90de209ec370910301a9) (ReplayFast.packedGroup 6 0x43e01380090136043c292899f03ae2782087c14d004e03941c785250012026c087822f13b214cc615842b1c82267c7ac8735172e1abc3448fe8845f009c072919b06fa17dc0a6838f0012026c7ea830921fe267c4d9898b1eb245cc75e839b0e6e0d04496414d804e1494004809b029a275c117853c829b466c01380e50a4a002404d82a306fa3e043308d7b047227648b5835921ca24b44ce86ad063626141a3839b029a0a3c51343598012026c01383098ee61cf47ac899e84730c244ea422f8ee61cf47ac8cc4804f206411780150502009c11c887a845f009c7b3899e804f0d640138819001205a44ec809b0546363c11787670ed22e5c5d290c1026627741b0c6b513c1009e013835986962062013c819004e2764004809b06b208bc3b9873d075a267a117d139045d05a67498168861303b41b04009919a252400483b713c1064e2938c60823f0d8c29387670ed22e5c5d286b10d5e1a9c352868f0d161724334877680130e3408f80090d6a21544a14009871a1ad408f80090a4e064c4cf4009823e0024293838d0d6a41144cf8ba3174208ce1ab885a823f047c4a441fb803607ea08fc38d0d6a0e340048309023e20644cf823312d10c2664f8527002a0dc46c790450612258c1ab8ba2801325240048a72876f13f477f4009871a0edc1dd86b51292149c8788b9d0ece3bfc87284ff00110eee8b5894921e22e743b390f913a90ede1db838d0bee413433083bb12921ad429390f1173a1cd43b390e5125a3e0c4ce43bba2d63b94073836113a90ede1c889490166136c726438d871a23321d6c3570e8d0e364a48383941227721b8d12100290d9e1ab90d683730dcc19481b7033a0a546a38f6903710d8627c90f9091234121accc1700290d2e5c88014868b21ec4a484ff1b590d0e39986a10a810d0678d828f0df9082e33091410415009e013814f00290c4e00a87e91c521f2a184c999193e22e2171c523231d0b1613980148577252c05988ce815702ac5e142b38bea11f423042b18b360c12157c38b11050aae37786e902d50aa601f815285433aac4c5423b88ee11b4460423386ae0c6c729418d9942366c0c641f9958e457c55041d786360e0c7fa41d1935616bc4d641af86ae1e520cec32903ad06161b58e10830312ec628416986de122a0a1c36f0301024e0ae8092823f0a8c08f40e381c60a82077c431028503960ae88ec81af0e648b740b589f21a32055c3530d3d025e2d190dc803300641554015925a005404b81af0a4e44dc7124015812e005405580e5016a1ad423e8a2913c102d64ee809702d206ba055c9b3035e025c2938880812f039400a8d8f10f501768778bb10021005649689d501ca000c06b8015012e02d4077896913c219ac3ad87ad0f662e74393805d21e207e202ec0e50156000c02e88b1030a23aa02ec36f065a0a0c3278f4500ba3ff45fd9137158903be077819d0eb61edc3798e3310f503be0018968816b025c00a80e50156000c4ec80b5047613e44568eff03f102d627c88df1dfe0aa204bc0d709f2039400180ef06de02d4293819d20f223744e7896f0a3a3f9c5fc823b031e025c4ec80e701ea3824185832d0f76263a0cec01513c102d605588db01560394077819d000613e406b88ad002a02d40e8833504ee3d14452805d201d0746341836f1ffa224415886311f0a182a05ac9d90a4602d20cec01503a103f646588a280bb3f9c5fc80971c11005607286b513ba067423b80ef17e2021c27c80ab0006035c89d876d0dc2034405880af01aa1da43aa876719da25a470180f501ce2e741f884f902ba14dc1198c491f5e1a2407e8489025a127c00a805c846706ac563419d88ee000c05580e501de25a427c85250a720d7c5f880871c06039c3b38769172e1c643928ddb114a09dc4488bfb046e08cc2eb83450566413207ec9d91e3a02748da40ef93ba06bc29384e510f5035e4d980e501ae13e407780fd0a4e32740fc819c855309ec4aa41f984f625220cec47309f214e43b48ba501ca0dbc001819d181225544f882771ffa171448581ab0b5a2b220cec971210a25ba07ec00301de11cc05588df115a2e3460440ef81ca035c0778bf109f2327410d847309f2149c29c80870eda1b8470e88fe81df039435a80d7000633b427c80ab115a039405582a904ee17145e88bfb1631035e00180ef057603bc27c847301fa067429380d7181207e2077c0e505c61ad400180ab09f20b141af886d01fa440c27c80ef055d0b8e23984f901fa21ea162c85712ba05a445342c39a9205fa15dc2bb12bd0ac615888de857726ec43642b191b62fec46885df0cd62c7a023c04704690abe29385870a790aa646d88a508e222ea149c81b11a9086e13b894883f3149c43f888913d2389c7e240e581ca267a0d6c9a5076e264a0c2c35f0356086a072c0e5035a149c27d818521360d5c1c28440830b07e40c240e583f2039449241ad835a07e614984fb03f10a7e0a08bba852703944df424185623e8a117d0f9137907e6236912c81cb03944cf4199865e1dea072c0e5125904ce4b4875b13a903960d7894f035e04cc29b80e5020a278485280870d82189c57a87390dc20d642938ba3048225242398e1d04f223fa072c1af15ea1cd45ce8b7f0242000c09981f9172e42643448e15035e149c1c28af50e6a2e740cc80ad16fe))))) (q (q (q (ReplayFast.packedGroup 6 0x28e01380931c2e028c35989a08147024c0138e17135a025683d80931c2e0a2470180f517e2379428984bb0a620a8c2f78095085e13d424b86551ec9024e46680a301263b344a440a3933e363c05a88d10126267c6c780b506de028c15186a30d060304335828305023ff45fa8bfb150502d64cf8d8f13aa024c4cf8d8f05461a8c341866b0182319453d40af99e60eac08280f9013a04f40bb80411661028e4a48383015e236c6c780930a52028c46840af870622e2051cbe51bb5024e4a489e1015e1acc4a48093015e028c1ab83a101e6236c4588f370f8e1cf43d781af061622441448bb31b9902be001809311ae028e1ab852b1745024e4cf8361133e028c35b8955133e028c35b88df0146267c04986b7172214a405989f104b224ea051c093000625440018b9111ae000c29480b313da096449b409b8c2a277a049c99f01261adc4f040938006267c6c78529012627344f788d912a62794280861508de0e4405984891bea18cc5f787bf0f86248c36586e10e3e09f421b80cf04ae07bc48240938006363c4a8800311ae000c4e580031c06039c5f880870a52026c244850113da37dc22187bf0bae1d5404986ca8137000c4f1409388660e8a013c00313b500561878fee80130a541b6832d1b06351a001c009002a009c0014009802a000c0518008802b00544b4402784ea002200ac525002a009c04d84ff0a7a1da43768e450a4a38a408787f2804f005429280270126026c27f853d0ed21dcc376873d1c8a047c189409b804e21ea049c0930011005600482c5002a024e13a919a804f026c013809312d1026e01380e50012026c06b80b5016e14947ac87350e6e1cec5cb8ba50e66377c34480af09fa3cbc50e866113b23fa4246814b182633ea057c0af13c102d605a88cc815f009c07280af0012026c292831b06ae3e7430880d7012609d4676837d1f0217dc351862702ba03bc0a640d7804e026c2928f590e761ccc87289d4816f02dc7d240b5816a02bc004802701ca149c04d835706360e1480280ad1f4a392c39a90af074227647ce8611233a380c1138c1301ae0f9485040d786fa372205ac09b004e149c18d83571c961cec39990e50c3e261404d802706360d5c7258735015e0e8404980e502ba002429b80b517e21afa05ac279067a035a057c93d0137267c004827b01360d8c01384e309fa267c292853d0d4e1da45d286a50cd2199405a89d902d22334292853d0ece2e5c5ce815d01de395c7d78df51d0e02bc091858b0b92109a05ac0b50012009c4cf809b04e614947ea898f20f2245a05ac09b0012009c4cf827309c6149427e853d0ece0dbc01380e5001202d45bd89d90206275205ac02701ca002405a907913ce050c46d40b5828e24c204dc9dd0136267c01380b502d2233423b88950a8102d6013899f13b23f5423b85410ed61ba4072851d00123294073816b04ee23ca04dc009016a009c072899f028611dc2a0876706de053c08188df0012009c072899f06de11dc2a087670206050c04d41478286227a081cb97173a147472b8faf1bea3a1c05681210c221a247d282e11826051c081414f801202d401380e5133e050c23b89d91c42237c0048027133e11dc072814313b2388404dc09b112215043b586e9004e382c8ac816a816b267c2928027001202d44e980ed21ca1dac13b86e902d623f205ac99f004e002413b847713aa149405a88fe829b380c24c9151158e2bf40fd8afe82870dbc3af411f870e32043f94027804e206204dc2770011009e013834b023e002400a8f630136050c808814d029e11b486488c4829f0e1c8348691219222ca0a1c009002a3d8c0a18161029e13ec85e90451151053e00a814d023e0e1c0048f63222a053a0b0c14d0286047c1c383a1001200547b185370476053c27d90bd218e22a20a7c009002a3d8c04d90690d2222c20a6c143001200547b18bc71155050e00a800904ea047c00480151ec608ec89a84fb117904ae16c88b0823f00540048f6304e622e207dcb970525009e1a58009002a047c13a802709fa13ec4e88027002a002413888ff072213ec702854301f637744b0411f801200541398519004f005400482750136064c3aa874b157e148c0a183a1023e263c23b879d004e3124825900b0a7e1a3c3458613016202bc3b38b9d1f5e04b425e87211322026c00a8537138a26044ab867b029a263208fc143023e150c09580090136148c835853f0d121d9c5ce8faf129e0484867896a823f050c09583910136148c1b383910012094c171811f13e104ae0048015043e0e641bc8c3b04e2147c7028c331f8e150c825900b0c2202b45e181d303aa46340958edf19fa001c6b482508287026c55f8015029e00240a1898f08ee31241398c50829b0ee421a820b02c1050e04d83910a46002400a8273132e14fc83487670d122e747d78121219e25640048015072209cc4cb9009015a087c1cc809b0a4614fc3b38fcb03a641a45ce8faf097a1c84212814303a226620a1c51f186646340038dd8821f09cc004409ba2d60052004c0091291009e292838706cd002608780270012026c292887b20ea38a48b5892c821f0534004810f004e039404d851d028632944ec80e70d6a075c50e84fd13c1075e3b586e902d60a0c47f414d829a0d0c3e2414da1822772087c0270012026c0878345133d) (q (ReplayFast.packedGroup 6 0x14b452542d58a5a4402162c08306a9089e7388814843b32d410e822714710ab66d7898e851f0a3c48542ab977a2222149c55321010a464948cf8851f240433588ee850317844e8427b84f60a0447388fa8503177c2ee88e084f7273c47185e5121109662c785d081db03a4076887c80031644000425780f60042125c5fd0fed090636483d1004605ea11dc35b17a61d1a11cc0e706e63abc6e786610e9908de2df8c950b8908be11789ff150a079c53f422f845e27ec0f489f8845f07d453e422787f228f210ec4050b09082e579862b160907ee21d81ab8356273a0f7c24b06a907b62758d5a8397072c47b41dd85aa0a5419d41d7965207a407841d386923c8a0e8c5110bfd073618f831712f1072e18f831511e506f64e0869112fd057e5508a0f02be2aca0d7ccd9009a38d20d5c615128906a66ea83d10c4a44aa0cfc4ed0b6106666b28cac83270be46f44191870e137208dc48d092a046a0c7c40f0971063678285488317132440484f482d70e1477b8eb4820b0d741c38529063e34043cd8f9d074e0414700416981d20aac7af416184e624b20a7cf3b1c72077a0a6c0e306a9052e2378fea818b284c52980c514ed051e2a78f968287211c2ef88748267228444c85df118904be44e88c08253213441f88708247049c09488ae823f385c0134111882e31a2000c2dd0ca21c0c34980010f4a1c4c638410f840601aa082c5c90ca215943374003800611e2081d00d0e1903e6085867b096503ce0f981ed161d03c65998b1d03ca2d22077c0791cb503961c390de81af144c5df8050819f14bc60c408f819e20ec047883c819f022c04688e0816f020425540b18a263a5a04ed0cd1605025e28290f680ef0f0477c86a9095d014600a89d9004e14bc03b914d00a21af203bc027002a2764289912f004e01dc013851300a2005404b89d880ef00544ec8513016101460138e0300a22fc400680f50d6601dc04e805f051901de00a89d9004e1acc028851300ee02c62418cac80ef0034034828c80a300544ec80270a5e144c656800d17e2390c62784f509261acc6f2837d08ce01dc02885ab22c61a1421e85d708a6384c14f899f13ba03944c5830d12d101de01386b3001a06441444051804e2fc4289837d001a00544ec8cad01ae10f42298ed900ee14bc35985d71c0602dc0b7830b1c86021c6f28467019e01441bf899f131627544b488cd125a0d7c14887170dc6087405880f081cb18d47b8879881af009c00686611c0602dc07386b3019e267c4b4892d13160d7c12040b7804e144c00a89d9195a1acc0be80b70b26120a05bcbf11c86380c07a8e0900fa379428f817d199210848b0841e816b11446bf40af9d9202bc5b18401169d02be202904680a3413c053807b09a900a600189b8801b00a4139802903162e4400a89d91d26009c2898cad1b9a04fc6e286b9090600544ec813f001a002c78e83e100c2382406082f100a1025e89f86bc8053009c289801513b244bc35e801513b2009c6e683790a26346c5c883ab171e32b429786b3005217bc005801513b2120c2178f1d07c2018404b841f22c63b0200ac0150147381c0134015802a25a204ac5310379024e0b682fe802b028c6c78093004e09dc0578e170d6e00546d480e7016e365c043827b016a24b404a89e7131a177c38d409586c619ac281875b012a1ed44c7871d0bbe08da05bc36311e602dc48040b584e6024a00ac8df121600544c840af8146363c04980270d6e36a407382770a2609cc0c680af13aa12243ab40af865a024c1398da901ea04040738277072a363c13d8e170976237c485893b035602bc05a905b03963da47ff8353053a1a64685859704de00f451240b584f627c46cb836f0a2627446788ed908de1e4c03e8ac5092e45f2057c277121609cc49d81ab06be0cb4057905b1ed23ffc1478689096a0ab2057c93b13e2274430585e11629028e01380930146267c06b80f30a620e740d181a91315028e0498027014636dc359899f13c202d4072875b11a2305c057889f09c2230a072c38706ae1ee439e83a50632077205ac02701261acc4f08275016a02bc072876f137d03961298507124902d681c8737174a04ca057c1050a26453405784ef1819028e07280a3004e03bc05a809305be035c079c0f31161035e1ab852b01ad03be0518027012606044d6897905be37942948da7117226943e0812f09121b4c26140d7833e262a051c0d70146039635186bc81af379435e40a3804e36dc466899f004e03bc4cf835701260e6401380a31b2a0d348a980e48147267c04980d71276033c05140d781ae009a077c35701260e6410f8dcd03a603961c2910b0751035e676828d012612ec607832f01ae027402f8f691ffe36240cc40d7812607346078e0306fa0e646db851309763b4c6788ed9229e09bc61d807d1a16125c27a8111099a15146c88be9083a18e40cc40cf865e0a3205bc66b0a060252051c3871ba1024e0138e07012625a204acf550d49024e04a80a3004e024c05b8105129902560518027012636dc04a875b0f5a3d4c4a040a38126009c0518e1722620a2205bc5130a621b9c7c8818e8147024c04a80271c2e36dc35182a3182e028c05b80f3131902de7f8898a814712ec34e868312b606045ba40958126009c6db80a3012a02d60798990812b024c70b86b30129) (ReplayFast.packedGroup 6 0x34bc0f48329030e143c46891bd0cc23e2c15b82bf160606641aa8c51055e0dfc79283a71189061e0b983ff012e03ec01380750d66031c24081ed1a5e07a4194819f00c205c489f89d90d3a2c0c04e8c51055e0fbc1c3900d1e4e19148de8d2d117d031e0138075090207b4359806100ce03ec04b817102e6102c21189d9013a0a4c34e87290652322c6dd80c681ef025c07d817302e2009c03a848103da1004359806100ce0ffc185818701ee0ca417491770a9243a434184f7237a22dc46983871ba50ba627484b103d31a0c8de88c6830f120460c8645197103de24081ed030e13a429784b101ed061e8bb88d1237a100c639828481f701d41ff802702e205cc2988db717d6068c8a686b3007a0e741fe8f11222245dc27580f71956108c7c591bd133a2534178887a81ef276434e88791606027462882af08160fbc8b3900d237a06f203ac02702e201d407b8beb07fa3c4207bc07507f6025c0c38afa80eb019c0138075012a0a2a03ac075004e14bc0b883ff012e033c030818d081e134c24a90ef09e6119c033830b00a603dc63980fb010e22e436a833e81f7033c5288085015a3484418808d116903de07b80a914a101d604b83ff004e05c40b989d900ea0274207840b03da2c0c185818d09d214c425880fb065220dc46890a9115903ee628833f01f61cd203ac02700ea36dc34e4075884e1a7403a82ed05d23444013817102e610540f6840121de1af43cb843700fe3f1c146407586520fec57d8d11012e009c0b9841b0a8a151c3cb84111b7e01d47308ac715a23d340f4888e886f3b6c14544118652025c20890e90d062c02208c2ed05d234442088deb051630cc146441182e205cc20090ef09ea0204041826f1f8e0a221fdc02702e21714208841903da4254119c9d9013a06561498cee818f43a45804097886e008c04b907d02e2025c1198bdf018e276404e819517ae0a2c11980c70f2e1a7417683fa88770a345ec86bc886f10dc06380970b8910de1198097086b2f7c2124233818e025c013852f02e205cc20284350046080c2288d57239e04541ea907f0926153c14682330d7910d6013852f012e031c2e284251b46444c0b8840519d2120c78b86bd1cd22f641464425884a2bea1f8cae1079a2bc2119c37b1dbe3a6a063c435012e08cc0b880c717be0fc404e4435812e08cc5ef802702e205cc0638afb013a1094011842b229a13bc34e843385260ca41ea86b3052233ea215c29307a5031e11980c71351080e0118202884b2ba41d68ae08467025c01381710465031e04b802702e208cc063438989d635946d190948467193c20240c793b2025c1ff830b0a5605c45ef809d0d121a747118191065208ca04bc3ff004e0c2c21289d90a56025c24086b3133e278488b8735173a2bc475980c701ca21ea04bc3ff10f6267c1c28173004e10944ec817106163c9404b835b0a56388c7ce8689013a103c2088af10c5a2bea04bc30b0712273c23d838313a6262404b832912d1109e207840b082245d2212c3ff004e05c4185842510f6033c02984271e2a119c20784d70d1226540468b991d0d109e06783851e4a26fa212c0cf0a5e0c2c89f86b309d6359434484251c463a4437589951ec22682212c8651d223cb2211c52f1aae102c0f684d2884314346e544058a5e07b4870819888070cdc1cf82b7057e0d52200d01518be0cda0f5c1eb16950ffe06b802687fb05c4013853103460e747c98bea87f709bc10f828c87e30a4c68343dd87e20f721edc3f107b5000e1f8800287f316b44d943f7880626ca02cc05913650fd623489b287e711d44d943e5880226ca1e6c3ff13650efe1fe89b287770fec4d943b987f226ca1dbc3f713650eb61fa89b286c70fcc4d9430386c62d5a0f2c325060500060f280008757087c67842359d3208d212cc15d18ad03e628b80f8806b00d412c43a5863640aa088c57302210e8e18d905484db0e64136439b800a45b21c7cbdf20ca02ba1c1c1ed1f3d0de62b98eb086870d0c5a04371996e12348e44367891a46bc65b81350171066e0cd8df486c72af425f8b6e813b02745594361807a03bc23d8f5086bf174c27a4281911a02cc47441338d8a0a0202bc057136504be099812e86b31ca4656404f8b4e013c29783ee861b29641868f7514890d3601f8f3f0f22054a1a5c17f238a2062087c177021d0d1e0e58bc718ad0d168ed89dc846f08dc0574343998e28ea057c0af084626ca1a0c9b30b8a02ba18dc511004d0c66279849523a6004218bcc271af2111c615431598f2009a189d14d004d0c3e2988026839b0e7464380268397072c0e68d4b1009072e0e587e4861b032406389f480b7016c4d9421d88420872184c3530cbd087610e89b285df40f44d9423597ee01420dccbc5037108c62e38d06836f06dc74241fd870e36e439a8b97063614b48578e8703fa4402105c505171108162eb8629041507f6090868922922762087c15f103101c66bc905c805301c4087820505de012c0fe8d03046a0874014852f03da0bf2101c3d31cd60f42087c20302e201cc0b88cff040a46cc0874071980e0814118842100e20bbc34e897d160508c6177817104063edc8434071840a0bbc1f8821d040601c20d8c1e9036208c438387891d390c0e14a839306050bfe1b586fa85e3459c4e142e392de27c433589e685c3))) (q (ReplayFast.packedGroup 6 0x2c0c5388a7b006229ba0d9c3b30236057408f815502c5046e08d832b1c1d046e02b805502ba36a46cb811f02c643b453a80c915e211ec08d8baf1f6209cc13e82808237365c6d48025230a01f42978d971b52009428984f50366046a0b1cad902c62aca0ebc015065a337a0c7cbf514f1050e1f7809c82071adc01340f38af231f2078c0cd1cad035e24a9094801b1aec06b86bd002605041c9817d1cc6063c030806700d2079473b829b050e003408e40d7865a1af2028c1d701e603c2009c0131882050a009c14301ae05042978547053e09043048e631b82425400f810309e605440288235012e02d40098424853f050c824814308fe05040be832d053e035c21d40138b8a0cbc009819d056216f20a1c14102860c440be82f3068332b4013431182820b262028026828705040a1860904830cbc03a41438282307c0a18305065e0cb45988d65033205dc1a080d70d7e1b047c087b08287050434b84cb098a0fac0058005048202bc0bb81430896115c125cac1004d050e36483d3028612aa120c64b033b17140098bec81af009c06b86b7031e067206bc0270a5e035c0ce86870c9e1af20cec0270282067434140d7804e035c29781410a221acc35486ab0a92120c12582c9035209041888e37097242520d4c02303510c4624a82411e2e007408e8e63065e109a164c14102ee0a7c71f8d7117c6400471b83eb05dd092e01386b30a5e14442a484830282452433886770d2e156c2148c2a8483009c0a0819d9c7e0674794410382820ca43048103195a135c34a89730482120c12584650d79092e12583a28483040c19481410c1214bc656914d0c920904212419d828214bc194860909a613cc26b810312e60b24665819d225e0ca4061831103fe3cf2188cf5d21460d4435e85d51c79044e1c28112831f32bc2978141065a287c65b817d0b46063a17fc0130b89026e01f809a85af381c00642bb8a520e1c5ca8dde83af075c58b4255852a0c941b58b2f05fd08063bf845c838b0b141af41b386d60e4c14a8ee1197a01ec76c415780ae282a0a9c0a51fb2054a04dc50d00da47540ab40398b8a004c2de403587e60fd44e7401b870a3c9a009c2010b722fa42ba848100362b1410985730ae216ec2a7855d03c6026c25c82d71aea004c0d98b2d006a2a24549803914d100d601a8b6483671c3c38281b316820a9c57c409b890215cc2dd82150909006e00d820115a1006e2dd801b0ada153c16b857300f3283c57083b715d1006e53a856d0b7215c42b785bb090e12645fa8079042615d42a7809b07d635d40be8ad9038a2fa45e18de100360c4204dc5b90b76121c03c85710ade12645fa81c50ada15cc2ae81e3093a11c45f48aff0b1e00d42e4870f0f52194458186bd0b8e10f41cc8bdc80f316e42dd8487090615cc2b7857104ee01e424c856f0ae616ec2dc827700f21e8c35b827d0436095415d809b152d095603c8a75128e0954059849f16e101e628782f1010201e4231449f8bbe226a24ecb5116ba0edc51f44999d2a322421e86bc890b12145a6448b8f5636c2244c54709e9121650683b715cd12062dc89dd0b760fca0eec1dd0679045e08b804d02bd0a8615089d888fb36c46948d930f7911e66c982ee88ef1aa46d0446d88da11aa23ac52f17fa0bf484a4341815e192c1a04473992a3304057447194262b941db8aec88db1b144f0446b939e277c2f2892a858b0b1427a43fd86961b24057401ba0a637fa009cac50026006c51a43b58c9608721c4c69d1606286c0e3c3fd1205050e2a883cb085d04a6094884f0bc2050a081c453004e143c1c488190a1a040c7658d7f1d1a0c9c61881c682070c6c0138103074211aa081c103004e143c1c488190a1a2b8487181ad80ae283a081c027076a040c0d642098402430a081c32506d6143418d82950d720fc42e2810304120b3a0d6c0270a1e2664013850d035911ae1f884698c961af21c4c02702820ca41c4817c87e3151c1f88afa88cb0ca414a836b214615fc0be810719751176851878f21850bce27484eb05e50eb61d6845d15c60d8c575445d879a0ee456e44538a26009a179c2f309a10eb65738adf075a2bca224c6531fc5111610f8399178e3612221c447095511062408026887f12dc5b44437953229ac25f8a8e88670a9455540e590560394449442b951a2a3c1d68a94884f01d400e8f0c884731ac08e4015802a2762208cb6f075a2d4a201c33300e91006212802d22e10ff634888f287f714bc61543dd8a9e12e21d3c06900e90bc606080bf008a41ca174c00507a90afe1758ce681430a4c05042b7956a2ce425f8b44840732c4589843e83d33b7469d8460838f0574039805713e506e61cc81b8830f030c129803b0b12071c388874507ba12ec3cb4171904a22144d5896f13d603a472840fb89ae103c0cc40c7881e102c6ae4075876601d204bc6b9004d01d603a802702e6031c04b80fb0a5e453410140fb818e025c011806f008601d4013817102e6276404e842b229a13bc2198186812f05cc0138075018e03ec359809681f734bc0f6848d17be19242124097818e03ec03a8097004e05c40b981e906520adc8978186856f05cc04b80fb03d20ca4063802702e20e240c3c9d917be03de34e809c818f03ec03a809707fe009c0b881730616120435981ed080243bc06380f7044a) (q (ReplayFast.packedGroup 6 0xedc24691cf23a2130c11a806e802f0bdc00b83b7239e355a00bc023002e16042318358802f13ac561801709d601d456a4017822213ac011815d16ae13b4553816d098a2ae40f684151aae02d4312804114ba2d7400b8b2a89db13ac0888b5703e6008c03a80e70ac63c3438284150f0603cc5aa8b590c5e152a275c0230086102c037414b93ba21ec1ad814a89cb135c2cb82f70acd138e4c0899910e6270c4e88fc312c5136e17b864b03190b4627183b705ee07b41a084d105560b442b98c4516fa192c67742d185ee07b426884db0b8e0edc17b81ed09a20d0418d90fb0b2e138c26d869b031a196c27285c3083a01d416982d106e63632272c33304fe3fea271c2f7020e07b4269816d09ba138620e807889bb15cc1ac44db828207b426244d9937e12764f089dd1bde21ea239d02f1ef9082e4ea892d10f6082c4cf43cd85562f6a190c48d09850b6e5b38b6d079a2d420d0c21904f230120b7c039033a46b2079c34106360aac07981a10c7e34f401c816f06820c6c15581a109ba0edc079849d0c7e15bc11b860b17e6093413880c1019506861a083b701e612742eb84a3015e05b40cc8ccb05b6068422a817285b707b417b80f302da134c0cc85a306820aac18d80970c1609cc00685c71b3a1a6a0d0c34105560c6c27b84a3034226644e8856b118506864cf887b0036233200bc01705b61caa0b9c16d02e60bdc00f8ef1034228647f0811c81e713842bb80f308e6136c1a082ab06360edc2718b0b09b10b7616e832089c7115423944e181e611cc26d845505a503ce239834105560c6c26e80f289bf09f430544dd8c7e34f469b8069007103ce1a0831b076e1a0c23984db1cc60aac07981ed07e2019c03484751b8e2b4c8de890089b70d0415583b701e601d41d3821707e111ce0bb813b08e60edc1a08c291ff20edc26ac459019511ce0bf834105560c6c057863f0ade34f42df8ea70b7905be1a083b7074e05bc0cc91b1093a11cc057449d805a30a2239cccf0c7e0cd424e432986520ccc0b7810702e606642e3835908e513365708ae906c62bc2210c34516d62d941dc8b5a81af132c246816d0841009e06b802683a3074401342d785ae009a23ac475004d026e04d802687e30fc401340c7818e009a265ca1f004d03ee07d8026898b425401344218842009a261cd2f004d0fee1fd802685e30bc4013404f809e009a1c1c383004d033e0678026869b0d3401341fd83fa009a1b0c361004d13065ff8026896f34b401344b59b76009a251d133004d06660cc802686b30d6401341ed83da009a0cfc19f004d06360c680268943444401340b18162009a04ac095004d0b7e16f8026893f45fc013449d9e2a009a24cc605004d125660c8026891344c401344879b4a009a240ccf5004d11fe879802688f7422c01344719fb6009a232d073004d118e83f802688bb3a54013444b9b2a009a21ecd97004d10ee6db8026883f2fac01344058dce009a1dbccaf004d0d7e654802686a31ca401343259932009a18ec687004d0c46601802685ef14bc01342f38a1a009a177c6b3004d0b8e23f802685ab11ec01342cb8a92009a15fc547004d0ac62a280268557143c013429f804e14347444291a12e009a147c6911321095e06c82bf004a095a12ccfb91bad0906148809c83cb0aac4b441d784b21d8a0c3c0431a6103f620f82ee81e3128c01340d59a7a34da066c35d05a902ce6ac8c6f015d02ae02b83f301a9018e03180f5015600c40398a0e8157009c6cb80870062086c05580b301e102ae13b8097023e03f2050cbf5086d018e0318273012e0582031c02701ea20646cb80871b52025c0188103023e061c4ec806303ae049c066821b050e02840f28da91b2e009404b836f076602aa0f2c025140203645d78c831d1e128c7d840a186de047c6d58723052a0c9405041d7804e018c081818701ea20646d48d97004a025c018836f023e075c14383b3015609046d581e48483090444840ab9a1e3d5c7bd8781060a37843cb80aa84830a3c120847b033e0a7a120c60b04810a7e1e086c7015e15bc11b428f8d0643a451f4241825e22ac18e8a3083cb1c8c14a80a083af025c13b80fd818603f457f4063830e27640138d97010e00c40eb821b00c6033605980cd1e0d018e0c380f5023e276440c8e71023e009c0c381d7043609dc07a81551b2e025c0188a0100c631fc06180fd236e29b20ebc18701ea047c0aa89d900620dbc34e8a0f1eae010c04e4187804e03d46cb803106de033c7d881871eae283a0c3c09704ee05860618133868a2bfa07ac0271b52365c012851302060dbc16b8e071b1e005465680f5075e14bc62781e5019e31ec12081d7028203ec20c8415081e01a40a086831a7e025c30583b3075e0a1c65082cb0b063b5c17b8bc30266014413d8b3516ee061c5b04133812e0a1c30583b3051e0b8c0b081331619090600a8025023508d60b68fb483cb14bc1d983af0912004c05a8fdd00f60514008817d008615b421241b384ee03020c5c0490e0100c601383b30061046e6278ed900f6046a018c0311032014c00a8513195a075c2a28d971b52009416b8e0706de05f40a2807b004a313c1d7811b9fba13d2018c5131b52365c08f815d00aa015c08d81b3097614bc06783b3075e058c8c48c1b0016012c7d88cbd04e609f40c580db0502) (ReplayFast.packedGroup 6 0x1460208029071e0eb410a81f6808300a4020838f079e010609d822f0222309c0cc864b043a008c87183d300de2b1c2be80411e56014456d82a707ea2582088c22f01ae08c40118110846300d4117821d0c7e092a117c0290efe336427588ff142e35e46ac810b1b2605ea0ccc3f511f104ee01481ed05de04ec0cc822f02f2130c7868021158a0f3c1f6900d05a60d644b4422f9bf6010c266419983ee02bc0be804d186d04ee01489d9022a00b4088813b033205f2088c19f006a0444686863f187106666c9821c827713ac86d843f19ae035a08ac17f00463c3201ac03501cb192c06bc3b915d1033665c82ca806b00a400a803516260fa201ac029002a00d415583150efe021c1778313012e14848328bdf1b26439c0be827f04ea091418580cd11ea03945fa8a2e819b2fd4117402985ee0c4c01480cd01ae193c1bb40d78c9e0eda066c0cd00520efc066802901ad0336326813b0052033417181f7184a35d4251802900260bdc0f68199022a05f4800833304610b8e01480cd19b61332066c0af019a0eb209dc2f3091a12bc014801305ee04ec1b886531a2504ee01482e305de04ea171c3210996436c07e413b8642042c179848d095e24a401482f709720fac057800b235e0b8c6468c530f5500a622082f7076e07b40678029027605fc0be814102ea192c0578d7d03420ca617e81f9942e23fa0bac21d083a00b426e413b888207b4033800107b213140a0864b03f103361ec80008053033c22083b7074e00a40cc80cd087612142e380af232a0f5a066c441076e0e9c0148177065207b417b80cf033e128c0668fd9031103360658ff9084500a61d380cf0882128c09d802904f209fc06081748053033c22083b7074e12140578d7d005204ec090830b05de025c50d88f71122033448544858882025c26d4481a3160fba23bc097133d10e64df846f13b910ce25180148857123c32984b4880b461c053840486b30d645a1406d80da284207fc2f301fe446a166c681187a0cc416643bd95960a0453c41b5877a1c2c0da4411851a2f8414543f784ca07321f8c2ab088e122a174c3e907ce153c17443e588222d7a1dccafb07722bc21eec35b22010f4619e860106750efe5078afb07ee2b821a5c599007102968518d58806b02941f440198696191400c80390906166426640198c8a0f7466683d1077e00d41a58647015e010c6d1801887bb0f44322848306450f46322834b09060eb21dfc6450696120c1d680f3071d0d2e8cb834b077e0ecc2419197077e2c9417986bd03da11da1dfc6430c7e0efa1a5cd9f232e0d2a1dfc21d015e0c8c59242db95f601b650783bf15d1007e30a88fc803301cc03681e305b6008400f8ac516d22aa45a686510936006203cc07900710f3e32583ac87770eb467b81f686f318fc5f64377988a0f3c87183d10a9e39bc10e43638c7e117a0fbc48503ee28dc1b18a3886470edc8a2838e80f301e411a8468822340d4088802d02fd01e611a864b06360c8c16583150a421714109821502fa05fc090807917c623344cf811306f22f6449643238c96120c2e28215042605fc03c8447005a40d415884aa85bb00fc58d806e859b2edc80642358c9617142ca82770c9604ca0fbc48507760f945a540fb80020f6417b82ab092a017c24691d109960194240402780d20a9420a8235004e0e9c1398097036203ec0fb85c71b1a098656988fe804f0e9c033800107b2050473180f5004e098408e42a5812e06c4033800107b20bdc0f684d3028207e20ffc395057e09bc38084f483f30bdc16581ed08360d442e384d0836301a400083d905ee10640f684d309a205047a541a997ea10aa02fce5d00be035e00083d90849017e02f80b5842201d202fc02300be0f5400985c680cb0bdc0a284c90799017e01186251af200041ec84d702da0b4c0fc8968802303041a28bf514ce2a2c54083231535000617b801700ca01a400081a900be0c4c00882a507aa2fa42a784b904ee03041a28bf51521017e000801700d201941e983d107ba035a008c1a9002e017c000806900ca0bdc152811121c637541ea8d7908620aac2a78341097202d42238f89002207fc72c8aeb15de2b0c5768a4d03622b32008c0111c8e0b3414442a5876e12342418447093d06a600b800100d20bdc7498e2d1bf20d2424681a921c60c4c35e428380d21092000c01705ba0a940348001084905ce07a83fe8003081c0ff821100d2017c25d8d1907e205cc08182831d2609dc0608bf51b4612e41a2900d15162a745438a9f00022a020b9c0691b46084421983f100d2017c68c84670c9e120c03282f702da0ffc6b28e1502a2081c0ff821100d212e40b9900d0d523d344ee417387fe014c0b990531de61af41bb8bd906aa0a245e180ad01a61b6c5ce8e57119910ce03282f702f2051426383cd07e201a424182ef0972403420043f180d20bdc24684c302da3bd2152c2a5002d0b7610a8016854b01a417b82cb042a0fc200bc01705ba0a942198af1033e03cc25b8afd087226fa219c01715c110068de89d48123156c30e809086b318ec21942dd802e00fc02180610026139421242a580ea2b6403a8359003e05e40338013004205742008bfd099e336c5638aa115f60a940f985630e121cb456882dd160510062b6807500ce10021acc06f081e2ba211ac2f705e6)))) (q (q (ReplayFast.packedGroup 6 0x30c1de8acb003d001e01480cf0206137c13e800d0052033c0d8817f087205f40818e93000e124c12d805f004e3fe4062812f0b56086c319846a804f00a4013814480bf00a401280a7004f420c1144007804e003401481b102fa04d40bf80cf05ee001c0548025189e028c0c4400782060034013840d052216dc01481b102fe05f409a81410242039c0678e9305ee10f434d805f0ab210bc0038083023a0dac1d78ece80bf10f402f8129025e0e4429684f520ce065c27b81110305017e13b80c10189009e01480cf001a06c40bf843902fa04840818e93094603cc0ba8409004e09f40548139025e3c6413b81fa804f00a400681b102fa0504067817f087207b40ba859911fe078c2df84750aea07c2006c0f500ca040c014805f002600340a0802680bf0194081805f00020f6417b82f30012123469184cb02da2c8a02fc06500020f6406d828300ca01d401480fb1d26017c07780a9048a09cc0ed8ad3050229d202fc06500be019c03080db00020f640818e9301f209cc0608319052213147c5816d080103e6032802901f630c4528405f80ca00a402f40db805203ec8718415054901d619a8074803f06ac47e801f104d01961d982f702fe05f409f806500120dac6e180f9019e0f3426380db01fa0d3c03840f980ca00a4051810309b1019607c806502fa05040bf82f701fe114c21e836f08660b5c08083af023503fe06c82f7023a00b401580fd098e03fc19440f982fa050409f817f1d260bdc01482f3091a042418384f5010203e410d8277236e030c09640ff85ee086413b885281f3123417b88ff05fa0a7c565406582fa04fc0bf80d905ee416c06780f90212019207cc11d005a0efa06dc17d028204fc0bf8e9305ee00a40838dc301b6033c1e6838d098e09dc11280fd049e0f542a781df03f1036e0bf817d027e041c0a080db01fa35f41eb854f01f223fc0ef8aca81f309dc0f0821881b700a40be817f027e370c07f80f90206050474982f7098e0f7c06d8d7d080e042c13b902c821723fc0ef81f081b70dac05782bf09ea0b140c5842d0532036c15c855b0b06182c139816a81ff120c1fe40f9805210e2063c209030901063488980806700a41a24009814600a408580f9204605ec0d0819106622edc019843900c2031c08180411aae36fc20c80ff064219d433e89d921de0664139800901863afc34e85a90ab608a42eb81bd055a0e2c147850b06d20d145d341bd81860d145b9419986620dac01490ad22f60254143404181f206441988033176e0dac08581a120460bcc18a8341008242b414b917a808303e40c8833120462edc030810b03da130c6a782f3096619f40208341062a031c0d0802904e600240618ebf0d3a45ec2d483af01be088a0c8c1990321068608783a702f106660148d610d7906464ec80f9021605ec05181910d3a2c0c0c0838b033205fc185835b067e1cdc3768e73137d066607c902300520e9c35e8749051906460148dbd0d7903e607c81910332042c0de8403022a06841588447094a081c79541a18332042c07c81bd080604540c8802901f62f7c0d086bd04ee030c21040f9833206447d680f9089e07b20dec10b02fe0cc401486bc80cb01941b341a18332042c0d08029066617120d0cbb7042a04520ccc10b098607b40cc856d0332042c19084348333042c26181ed064205fc0bb83331ae211e20c8c029090600a417980191f5a042c35e81ed0662409c2618023176d05ee16a8382820b00a404b82ef13c220644cf838702f621ec87a819111fe0c7c75181051a021cdc4ec849913a9064604b899f05de27840bd887b0a160e1c5c4827f125905ee17789e1012e267c1ae802910321224466819102f627520c8c097133e122446682ef13c23b344a4835d00522064799898b0a5a0e1c3138503178225a449a827511fe24b418f8eaf1b9e06447ce86670cc6176c77d417b9b5607f44b4416b818604ee5fa812d868a2a5a088c111121a022c43a4111921a249a072c1d11e022f62064c0c304d60732048ce7111910226431808b122d01465318a4714b9011e2fa8090806b280c0648a6a805311dc177809707fe401c04b83ff10f6014401482bb070a0ea439a8b9d1d5212f4096816b0a56189c01a40298052025c02883ff0c4e14a41c3883711be011c28590391c0208b46e78eaf0e6a3c9c347868b0aca2e5c1c086b0808f20dc46f8d45113d00d64f0835b07521cdc5d286ed0e7a3c9c2858eaf1d4a39d472a84e70aca022436685cb0f1617a2014c035012e01441ff844100520c3c21d84a105de0c4c18e869d09ee0394023806900c2019c04a893f03b22c0c43c82af051e31440e3916704763abc0de80e70cc246f4762857318f9011e0728035094213dc014843b0d3a025c1ff817f01ce011c16181cd16060abc628823b10f1011e0728035005210ec220830f063a0c4c32580af043a35f406581a1008e0e22072c035094213dc014843b0d3a1104187831d06260bbc028809707fe0c2c1d3864b015e35f458182af051e3144768833f0e6e1bb47908e751ebe24942718387010e08e2028c02913b10106179810b203500d63278041006a0ed403a821701ad00d6014906517be00a401a80af00a2191412540518646449a020c04100a20394014877f07d20f9c8328bdf1b2600142a7827f043205ec1ea810b1925) (q (ReplayFast.packedGroup 6 0x43bc61180df02f1009e158800d00720ebc1d882d5057e004402581c506a6103c033800713b20054007802702da047477080f6804f0ac40068039075e0ec416a82bf0022012c0e28353004e117420c8069000e01d4014817922f60be477088ff02d609cc3058d5100662c32025c00d00d201d40038029009643bc24b805118cd012e06e80e102f100461d883af001a00e403480290096124400890ef06aa01461108225050d012e00482bf001a00e42078415000e276426184af02da0902008c3530012009c22e83b1001a00e420c840f05aa01a400389d9002a01d4279849101c643bc04280a904e60914008816d04c20bec05040118052030c22e800d00ea0e840ae8010804f0afc15883b1075e003401c8419081e105416a806700d20184003801500ea00a402280ef06aa012c0608e5918d6094c139826503fe182c32e8497001206ec013404b800e10ec2328131026e020427a80e30cba002424b4039801a001c02f804b05562f7c01c855300a20c3c232845d072e01141d88355024a00245cd84470849014602f804b0072001c0068bdf13b201c403781a9001a01c4037802917d2001c5ef805f00460f2c2288d79088e15f465d807904fa0a4c0068075074200a40ae805102da004203cd13d1af2001c006801500ea00a41438d57022a0db41288ef3200101be0148be9000e00345ef805f002a01d413b842500460f2c6bc857d1aae045465d90011786350201cc007001a017c5ef8075007201bc21d807100f209dc0ea84251aae3da47ff859d178501e6014816a80df00e4003800d00be012c5ef89d9084a003401183d51a4e111c004808f001a008c65d800717be017c038806f04ee09cc16e869d00a301f4028406f801a008c65d800717be00a4061869d0b5100e6003800d00be012c5ef89d900ea0e84014815d00f201fc041808900460f54693844700720024028803f02da01bc13b80c30022023e155830f08ba0e5c27a804507620532044c00d000e10d2041c00d00ea017c03f8079000e012c5ef89d9072610ec68f8071084a008c693844719760144692803f1f9901fe006800717be017c03a869d0d320e4c212829d00460f5465d8093085501e602f804b001a001c4ec807917be109422380070d32196424f4079810e001c0068bdf00be01d4014807906da09cc13e80c31d6e156c212802307aa111c2278115091e00e41288be3061101e6003800d17be017c03c84250046111c65d807d801a008c0438007001a005403a809d05b200fc04483931a3e34947e64079801a0114038843b08ca0c3c006816d00be001c5ef82ab002a0ebc1d8835501121a441f2802307aa111c00484a50966123c7de407183662f5a02fc00d00520bfc11a85c0809700a42414027804e00ce569827a804f2c340478a6514be296c52b85611b1500361d98027000e0054006802902fe05f406c8d93043a03f42418447005a0aac019811d06d601c41588b9a806700cc0068007004e05f46c980fd02fe129c014821d09060364158804b0171017648589070bbe2392025c027001a001c0be8d9301fa00a410e8483088e11440bf802d007204f402f4033801a001c013817d1b2603f40bf84a700520874241844708a200b401c80d904ee0864061804b01720c3c01980c1031d00e615585811af200246c385e2804f001c00a800d0072087407e82d507660ebc1d882b1057e288c0bf817d005a036403c811d078e017401381c304fa070202ec02d08ba02dc23f4027801a00e407e83b302fe001c00a817d01b200b410e82d507620ac415f8a2300f2047425383af020600a403f813d00ba12ac0e285cf00fa1c0404182f5018a094410c802680ff056c0258a17043223fa03cc007001235f41eb82cf04aa15445cd9119085e1174005815a80bf012c1c4404580fe097c1784039800e301c00a800d076605fc0be80d9009a302c01c82ab05aa0c54057839b02b60f04861811c8073040c0148007002a136200fc5531f510036003801f065a00540bf8393001a00e468f81030052031c03284d905aa03c41cd811c803f0034003801500ca007c24a82d501e20c3c20e839b07660ec42b9817f02fa330c06c815b023a011402f827d039d017e0be8045020600a456782cd02d609cc5e18364803f0ecc0bf80e70052017c0818007001a005401c807904e6007a03cc0291a7204ca032c02900f1017e13b802902c100e602f81030876001c01c80150052067416a80650182065413e80a90c1611b40624065800e165c0148277052616fa02fc0070d3900e62cb80070052040c0ce869d05261a64892841d072633bc2ac817f04fa00b46958351076209dc61d81e9005710e4578400d81ea1664003800d225205f200fc9d916060ab414786c517ce0aba006c00d081a001c19a81af001a1024014840d066a040c16684870b320cc400381a120020fba006c599005200e2003c029001a001c11a8038800f0034081800705e600241db848d081a104c12c82910ca611ea003c3b3001a00a40d880cf02063a4c0bf800701aa028c2cd806500563fe402f802704e6007a032c00d0146166c0148103019e001c06a81b101b6357c03240db80523a4c05340a380523a4c05180a784e60b1c0b540a3801a001c01485bf0aea06c40be8141029e040c06780d500cb009c02fc74111fd009e565827a803f) (ReplayFast.packedGroup 6 0x4400482d5002e106c2708005041d005e00482d50022078c00b801b9cce092a00bc01103c641b2004c01103c6005c6ac80091af1005e00080110052078c2e280fd004202d400d8f0c802300f400881e3002e00a401784170b8900be0038029051a00bc126803f833e130201ec001007a03c4008803f0052078c567802909c215cc0f18e4f19de001c14686bd17b203941688e3f000e078c014828d05161af45ec80510132021c0dc82ab062a2f54208837f140e001c4ec84331606060415790590a0a275201ec03d002100fe00b8010807b078c01485c4802f00a40f182d50b89004600080170022087422880fc8023005c00380290556078c00e80b50036004401f842705aa0c5463b828b051a092472380df182a2b4a00bc001002e02d4569803d00020b5420d83c3002e01848d98007005203ec4ec80b503c60a2c146825d04c60994723805d158e169402381f300860ada023c02901f62764181804381be07bc125403d8002005c00d80b503c604542124017843a0b5402c806c80030aac0f1800105aa005c021806f00d2001c18a80470b3e169c7f9803d08c2074c0c58410807b01a403780071fe6180c01e404780d2001c00080470786010c03782d500ba3fca034c001008e0f0c1e081e309d6010c03782d500d201747f9843d092a0bdc038c3ef022e2062034c06f03c600040218071008e13ac2d3806880f32f1c145407585560d02038c599081234dc192406f8086000416a806f08120d8a037c0430002011c1e180710b4e01ba038c2ab0ab610a4159406f83c6011c2758069802e286a023c00100860c4416a819e8087078c03a80290086000403a802900e201bc034801705aa078c14280af07820f0c226861d008e168c2d383e305de285c33f833b067a0e641e8825703ba405c1ba8f7904dd01d603880691fe501c60f1800700e2010e0218d3280e301bc00b8001092a013c1d98a1680df0004204859905aa0aac0f1806f0ab62de42f585be80df102416a856f00dd01a6034800105aa0934037ccb9092901a60f184eb002e000420482ab013e0264226805f180e286a02fc2f707c2221a02ec2ab0ab617c4838403d800e1af2017c2ab0199005e00081e3002e0b541558599081215d42ad842916f2397c260401780020f640f1802f0086102c0108ff7002e0fbc2a78005037d00be00082d503c602bc1e183c51aa6310c1254005848e0914192400183c60004521802f000a0efa000c02f007a0f640f18001183e286a000c00100e500f660f8bdf143500be325834a800b078c66c802f0b3e34a468c803d000a017402f83d50c7a2fa202fc2f7168e123422b405d9a520bdc18b84510c9e346402681e309d6307c50b83f1130e0ecc74d837316620cda017c1e309d6307c50d805d088e078c2318581005e35640df8eb70ab6168c1fd81e30c9e13ac8738d9313b2017c003845d0402206402d8a3d14060fe4091405f9b26439c0f1864f09d6307c145847d0562111c255817702be1fec581405d83c6017402f858100cf354c125405f983e078c2758a1a80bb078c2758c1f1cce286a01ec5790b9900ce1268e64803705b400840138036078c008817d02ee004c160820d016635641df82d50079004e008817d02ee001c00d83ff03c6017417b80131b82135c0198a1b0392334c80082bd056a3052019c02900be1712009c01b00ba00cc0f180110052004c2548a1a8027006c02e81e317fa017c009405d8022006c02e8ac715f607d4507405d8022006c0f180290b8a0174206859919aa067c69b84b7180e10e4552405d8036078c01482328037006c4ec805d00bf033c01ec00707fe00f41c389bf1e4e21ea02ec011000e006c4ec817d02ee0bdc0148033057e120c1ff88ff02de0ccc1df9195088e30ac0a8403385ee001c014818c803700440be84bb11fe0c2c197803d001a0cfc39a8b9d0541004600d82ab00660b5424a84ef09e200a400386bd00ee0e9c0bc80e70022001c1ff803d119a21ec4ea835b216614145e9403d800e267a00dc00707fe00cc1d3817901ce00440298029003626ac4cc803d10d1006e02e89cf11b6006c442405d80ba052c439405d807a26fa028c00700521af466e86ab1d3500f6237808d17061422019c03307b200045ef4033805200cc15882bf090603ec4ec8051013a109401e80b502f101460148033090603ec4ec819d013900f622384f5088637b2019c2c9007a00a40ce8032807b0b2401cc09d13b10046187908f000e00a41448011061e107c01e908f017e0264187908f000e00a41458011034600e400cc6030d79004618781a30692423c20f800700520144077805d002200640e9820705150176187908f000e00a4144405188a60b5c7694039800e00a401c4011861e423c034801080730a2410381d28023001c014828a801b04ac46a4007802200a40038315055600aa003c007001a00440818015005200e45e7821500ca34e420b89e100ba21ec0288273058e04ea02ec19f0bae12dc26c40398022040c003801500520e34139803913c221ec028820513b90146773892c80972394485884300ba3b9a01cc029001a0044003803300d20e3413989d900ea2bfc2d08be9030e1e5c6c6809d15a6048478c889080672f7c06b402785560b2a008c10300720b540068075075e0ec415882bf0022012c0e28353004e))) (q (q (ReplayFast.packedGroup 6 0x32005c00b0242009417b89d9000a14844cf8819022642bc4968bc712d10096002830f001b0d145fa819a80170bdc4ec86890016000c187800d0056030c1a28bf5004a12fc548402b9ace38340eb4025861e030c1a28bf514d90036002800305ee276455781271031002e18780c104ca002c00182f7061e052418282f7015a00144ec8e570dfe1f140d3400b8d1202b46da8005861e2332001c1050056084c01582b10016000c012800505ee3a9c3c6807100060c3c005830b05ee276429085a3160600b4157822718a20f74006402d8562000c2cf802b064e00bc187800b06160bdc0b888da80570ac435e8003004a001419e833b005a00cc339802b000223fa019c6bd074600cc2ab88ff000201e484440338d7a0e8c17b8d1d19c61e3426a402d8b32333c61e83a280070c3c1588025000a0bdc4ec802d09c208742b98105006633bc04e8cb12322000c47f4033856200b4109821c805b041418782f7005a0c3c17b89d9013a1a74688879705da084401e8410805b084400e402585620bdc002830f13b2009426680d72082311481a8573049632c41bc809c804b0bdc016400b800a002c0128026805b0ba41c7402585ee3864158838f0775002e082800b000a009415886bd17e21164753402580160cf41ba80330895002e002800b004a009e08286bc804b3dcc617400b800a0bdc4ec84f109d2002c16a845b020a1af47018f73209a1b3c2248e370285002e158800b020a0cf47b986bc8017002c19380050422084c17b810f1d4e0874367802d0901002e18784e9067202c41ba82b51ee60434225800b208601ec673839f04f21af2005c30f00163ec4138839f1bf9001608284ef09d213c415880050d7a01dc0154005997e0ac40138025000a0bdc187821d015e013c01a83c107920f1c0878b03095a00e4598803701820124671854d1d161d8201bc30f006e2fd453a403986160bdc19c801f18a236ac1c38f25055d00de02784ef16621ef4891826d0c3a17343b0904d0d7900d610e804f05ee276418790e7160629d45fa847d044e00d455d4027804a0bdc158821d015e36c41e081050055009600282f709d213bc012864f006e009c63a8597194e12ba01bc64f081a0d2a013c2f70071009617b802505260414736402590320bdc4ec8005020a13a427780250b32335425782131879009621f84e108720f0402b8568800b0bdc187815505d60b9c00281050426345a002c2f7004a00141e08d9305620872012c30f05ee052465884e9056208740268e8f175e003c20281530195001617b830f09d213bc258800501f9007e02089c6803b3edc154400385aa000a00dc10513b9006609381128023001c40c4009804a06dc2228ed4800b01345d7400380060014000855303c608dc1e2801f043a15642ab82ab05160a3410f86bd06f62f64310867300a2113404c805f180e338c50b82e5066d0016000855303c608dc1e285590aae35546ac828b188608f41d28bad0009000e00181e30002007c145828d04c60974002800906e63b3a004c1e30031001600282431d9e3562001c1e30002007c2a9828d1436354c00d80048003009c00080090005000600880010c9e0ed2004c2ab004e0b5418a8097001200dc013801100020b5427083c5003a03c440c81e3159e00ec0f184e10ae616fc2aa8e4f19de0ecc5818aff02060c141a18163055a0d1431582730122181c502403b83c620640aa818519060ecc8e24037819e009e0828d6b003b0044000821d05aa193c004881900b628f41fc89dc80330cf4651400383c60024001833b067a078c1458399052a3452001c011000203c40f1800305160a3400c801d0786009c1458399051a16fc2cb8c3501ca11a2013c1e3142e2f1c6ac401d8022000416a84e080330b54008800104ce075475b855b07861382001c00903c6072c145828d0006078c0088267003234e450b401980220b5413582450619000e0f1828d0012072c16a80110002000c5158b37167e006402a8824803318b43158b3b167a091c6688b1103ce2c82001c1e30012072c008800300aa2062001c28d05160b542188a2d1466163400e83db0e861d3c001862b003228c200ec03b006e288413289fc80230aac00481e3002e00447db801d183a0d041a6841e802304140f18009003a00440138017018600be57d8aff0c5a2bc2013c009004e078c7db82a9003a251c00880730002005c8d9806b183a106c14583b313b210dc56980a50d3900460f180090022005c01f81e30002002400e8027220e00bc6778fb713b20aa4050402f83c600240088017055615bc066402785ee078c0048017004d007600e800903c6005c1558314803b00240f180bd0012078c00b802f00220074021836308be0064146404385561904066401d83c600240088073002e025c1398395033e0c4425b801d1f1e15bc31b8d0f06de2f0c76b8103028d00be000802f0012078c00b8073083646cc68783c315a61154033402f83c60ecc01081e30012005c155831503c6002401e802f002e01d201ecff90ec900be00481e31f6e0aa41d98001005e09a42d08d0b07a100be1d989d904ea08b403984311d6e00bc008800506760cf45638399054606d42088d1103d500be00b83b300e6106c8d983c31a1e156c20885a907321a72010c1050519005e16a80728023105c03940098002) (ReplayFast.packedGroup 5 0xb7c09940018006001c18d887b0002119c1654001820a001c008837b0002003c0ae8005010e08fc1228017003e0d140e683f704e202b4077834719d62b2c37188f6803f002c57f4017820a002c00b8132800b0414001837b0016057400f808d137e180c00b8345000a2bdc16a8057142a1de410381d30349005e0ae81cd04be09c41a38ceb15ae0b5400b8156803f0414005815d14aa0d140e6825f04e20d1c6758a4880230414000800700360a2416f81cd002202b400f8c3101a221ec36e86ed20322e144df401f8006001c18d82cb00060414218800105120734056908f0242006c00382df00220084007815d05aa015c06986df0dd2283c0b38361040e41bc011887b01d203ac5288ae1158e022c6314011820a000c21c83f306be267c1c3820a801f001c000800f05be004440c90930006073424a809521ce0194212802305b5004608281cd015a0e7421c88190876424c2388b0318a20abc5c2801e801f04140b04007804e000608180110002001c08f801b13c221ec4b48169179223fc13e892c800f11741b580451d590006008810308ca047c003800f00020092007c003001e0d7c04d81ac804b001c08c868312d203b45518fd703c90006082800308ba0e5c2328103001e000408f80070052012c13b8ec71d86033c012400186d600040228ece80530dac007800704fa23fc00085530aae156414c8ee901750096001800708ca040c008800f055611741658029004a00ac00b402980ae283c3d38007005100ae0038025005309dc3bc402580060aac16582db077e131c6bb401d802a267c031801d13c221ec5e4892c803b00544cf8105014d003e00789be802b04141d086bc801f041400780630d79003e082849c801b0d5c0fe400b820a0322002c1050515000e17b89d90562000c0058011024e0012005c2d91316000c00382f7061e0e4c0058ab3029200344fb80cb00c6080c1b6827d04e632f411f82450502064c1738aca801b000c00382f7061e32c41c9801d055209f4195800f0536343c13b8301001a08ac1d88354801b0bdc623400b80060e4c17b8011000e0c3c029803100aa00340a4800b01960a5465e8202801b000c0088163065623fa005c00300620bdc0088007061e32c464d83b302b1000e002800b000600a41878bf5068a36ca005c39100060c3c290899f00160034859400b933e0bdc4ec8abf0722000c00a830f0a42217c005800d8e6a2e740cb81210025002e17b8015203e11cc1ab81b910b1000e0828003000a0bdc4ec8abf1315000e00282f713b2000c74387c50dfe42e440c4003800a000c17b830f0d12002c027830502423a3c14d83010732)) (q (ReplayFast.packedGroup 2 0x21ec40c90b300261cd40908b9d1f5d001e0b9881900022334003801517e2006c1be8e0302e6114c2968a0905c225244c5800b075600240b2800d12d1002e003801517e2021c00d8b91125a2bd400c873913b21b8406780aa800f041400380631355001e4cf800102060072002c01d00030414003800b0002) (ReplayFast.packedGroup 1 0xc0008103133d000e002801a8003000c0038009000221ec85987350e6e2e7437690571ede27644ea848d1d21000600088cc8013000446680070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23081 : (runProg 6 (evenMask 217) (s23081,get4 s23081 0) p23081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h64 h72 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s23081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5004 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1022 88),(R (R Z6764 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1831,Z2779⟩,⟨⟨(R u65 Z233 65),Z5179,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1242 88),Z7091,(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2073,(R Z2994 u124 124)⟩,⟨⟨Z496,(R (R Z5400 u60 60) u124 124),Z496,Z496⟩,⟨Z1408,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1408,Z1408⟩,(R u45 Z2334 45),Z3467⟩,⟨⟨Z671,(R (R Z5677 u60 60) u124 124),Z671,Z671⟩,(R u29 Z1554 29),(R u113 Z2558 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5043,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z6807,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1869 u108 108),(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z293,Z5220,Z293,Z293⟩,⟨(R Z1304 u81 81),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2159 u44 44),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z512,(R (R Z5473 u39 39) u103 103),Z512,Z512⟩,⟨(R Z1437 u60 60),Z7579,(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2382,Z3559⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5730 u39 39) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1606,(R u113 Z2614 113),Z3852⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5081,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),(R (R Z6867 u44 44) u108 108),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1947,(R u88 Z2879 88)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5281,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,(R (R Z7400 u16 16) u80 80),Z1347,Z1347⟩,(R Z2211 u44 44),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z548,(R (R Z5529 u60 60) u124 124),Z548,Z548⟩,⟨(R u29 Z1470 29),(R (R Z7705 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3639⟩,⟨⟨(R Z933 u81 81),Z5796,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1749,Z2677,Z3883⟩⟩,⟨⟨⟨Z176,Z5131,Z176,Z176⟩,⟨(R u88 Z1178 88),Z7011,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z1974,Z2946⟩,⟨⟨(R u65 Z447 65),Z5318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1376,Z1376⟩,(R u45 Z2299 45),Z3395⟩,⟨⟨Z568,(R (R Z5617 u39 39) u103 103),Z568,Z568⟩,⟨(R u29 Z1506 29),Z7788,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49),Z3735⟩,⟨⟨(R Z988 u81 81),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1800,Z2750,(R (R Z4944 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5021 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1028 88),(R (R Z6780 u16 16) u80 80),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1847,Z2783⟩,⟨⟨(R u8 Z258 8),(R (R Z5190 u60 60) u124 124),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z7120,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,(R u45 Z2084 45),Z2999⟩,⟨⟨Z500,Z5413,Z500,Z500⟩,⟨Z1412,(R (R Z7494 u44 44) u108 108),Z1412,Z1412⟩,(R u45 Z2338 45),Z3493⟩,⟨⟨Z715,(R (R Z5683 u39 39) u103 103),Z715,Z715⟩,(R u29 Z1565 29),(R u49 Z2578 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5054 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z6813,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u109 Z1905 109),Z2841⟩,⟨⟨(R Z297 u72 72),Z5238,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1323,(R (R Z7265 u44 44) u108 108),Z1323,Z1323⟩,Z2179,(R u128 Z3195 128)⟩,⟨⟨Z522,(R (R Z5481 u39 39) u103 103),Z522,Z522⟩,⟨Z1442,Z7585,Z1442,Z1442⟩,(R u63 (R u45 Z2394 45) 63),Z3575⟩,⟨⟨Z883,(R (R Z5740 u60 60) u124 124),Z883,Z883⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2626,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5094 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),(R (R Z6935 u16 16) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1954,(R u128 Z2883 128)⟩,⟨⟨(R u8 Z360 8),(R (R Z5286 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1352,(R (R Z7405 u16 16) u80 80),Z1352,Z1352⟩,Z2231,Z3320⟩,⟨⟨Z555,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z555,Z555⟩,⟨(R u93 Z1484 93),Z7720,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2483 u80 80) u108 108),Z3665⟩,⟨⟨(R Z960 u17 17),Z5807,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1753,(R u49 Z2682 49),Z4904⟩⟩,⟨⟨⟨Z187,(R (R Z5145 u60 60) u124 124),Z187,Z187⟩,⟨(R u88 Z1183 88),Z7060,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u8 Z2043 8),Z2964⟩,⟨⟨Z471,(R (R Z5332 u39 39) u103 103),Z471,Z471⟩,⟨Z1390,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1390,Z1390⟩,(R u109 Z2313 109),Z3434⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1510 29),(R (R Z7801 u44 44) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2529 49),Z3759⟩,⟨⟨Z993,(R (R Z5850 u60 60) u124 124),Z993,Z993⟩,(R (R Z1813 u97 97) u103 103),Z2757,Z4955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5026 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1032 88),(R (R Z6787 u16 16) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1854,Z2787⟩,⟨⟨Z264,(R (R Z5205 u60 60) u124 124),Z264,Z264⟩,⟨(R u29 Z1255 29),Z7141,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2116 109),(R u63 Z3018 63)⟩,⟨⟨Z504,(R (R Z5435 u39 39) u103 103),Z504,Z504⟩,⟨Z1416,Z7513,Z1416,Z1416⟩,(R u109 Z2358 109),Z3505⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5705 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u63 (R u29 Z1569 29) 63),(R u49 Z2590 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5062,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z6834,Z1114,Z1114⟩,Z1924,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u8 Z305 8),(R (R Z5255 u60 60) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1330,(R (R Z7298 u16 16) u80 80),Z1330,Z1330⟩,(R Z2184 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z539,(R (R Z5491 u60 60) u124 124),Z539,Z539⟩,⟨Z1451,Z7618,Z1451,Z1451⟩,(R u109 Z2412 109),Z3591⟩,⟨⟨(R Z906 u17 17),(R (R Z5764 u39 39) u103 103),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u128 (R u88 Z1647 88) 128),(R Z2653 u60 60),Z3875⟩⟩,⟨⟨⟨Z139,Z5100,Z139,Z139⟩,⟨Z1146,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1146,Z1146⟩,Z1963,(R u49 Z2895 49)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5295 u60 60) u124 124),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1356,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1356,Z1356⟩,(R Z2236 u108 108),Z3331⟩,⟨⟨Z559,(R (R Z5578 u60 60) u124 124),Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z7751 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2507 113),Z3703⟩,⟨⟨Z971,(R (R Z5814 u60 60) u124 124),Z971,Z971⟩,(R Z1760 u97 97),(R u113 Z2714 113),Z4915⟩⟩,⟨⟨⟨Z191,Z5161,Z191,Z191⟩,⟨(R u88 Z1228 88),(R (R Z7071 u16 16) u80 80),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2047,Z2978⟩,⟨⟨Z479,(R (R Z5355 u39 39) u103 103),Z479,Z479⟩,⟨Z1395,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1395,Z1395⟩,(R u109 Z2319 109),Z3455⟩,⟨⟨Z599,(R (R Z5650 u60 60) u124 124),Z599,Z599⟩,⟨(R u93 Z1530 93),(R (R Z7823 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2550 113),Z3763⟩,⟨⟨Z1003,(R (R Z5869 u60 60) u124 124),Z1003,Z1003⟩,Z1818,Z2770,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1039,Z6795,Z1039,Z1039⟩,Z1863,(R u63 Z2805 63)⟩,⟨⟨Z283,Z5213,Z283,Z283⟩,⟨(R u93 Z1287 93),(R (R Z7156 u44 44) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2136,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z508,(R (R Z5461 u60 60) u124 124),Z508,Z508⟩,⟨Z1424,(R (R Z7546 u44 44) u108 108),Z1424,Z1424⟩,(R u109 Z2362 109),Z3528⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5722 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u93 Z1590 93),(R u113 Z2604 113),Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5071,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R (R Z6849 u44 44) u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1936,(R u128 Z2871 128)⟩,⟨⟨Z343,(R (R Z5265 u60 60) u124 124),Z343,Z343⟩,⟨Z1341,(R (R Z7363 u44 44) u108 108),Z1341,Z1341⟩,(R Z2188 u108 108),(R u128 Z3310 128)⟩,⟨⟨Z544,Z5501,Z544,Z544⟩,⟨(R Z1462 u124 124),(R (R Z7698 u44 44) u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨⟨Z926,(R (R Z5780 u60 60) u124 124),Z926,Z926⟩,Z1729,Z2667,Z3879⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5119 u39 39) u103 103),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1172 u24 24),Z6984,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1969,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z434 65),Z5305,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z1360,Z1360⟩,(R Z2240 u108 108),Z3352⟩,⟨⟨Z563,(R (R Z5600 u39 39) u103 103),Z563,Z563⟩,⟨(R u29 Z1502 29),(R (R Z7777 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2515 113),Z3716⟩,⟨⟨(R Z983 u81 81),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1765,Z2742,Z4931⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5168 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1234 88),(R (R Z7078 u16 16) u80 80),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R Z2051 u39 39),Z2990⟩,⟨⟨Z489,(R (R Z5387 u60 60) u124 124),Z489,Z489⟩,⟨Z1403,(R (R Z7465 u16 16) u80 80),Z1403,Z1403⟩,(R u45 Z2330 45),Z3462⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5660 u60 60) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u93 Z1534 93),(R u113 Z2554 113),Z3769⟩,⟨⟨(R Z1010 u24 24),Z6734,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1824,Z2775,Z4993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5008,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1023,(R (R Z6772 u44 44) u108 108),Z1023,Z1023⟩,Z1834,Z2780⟩,⟨⟨(R u65 Z239 65),(R (R Z5180 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1245 88),Z7092,(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R (R Z2079 u72 72) u103 103),(R Z2995 u124 124)⟩,⟨⟨Z497,(R (R Z5405 u60 60) u124 124),Z497,Z497⟩,⟨Z1409,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1409,Z1409⟩,(R u45 Z2335 45),Z3488⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5678,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u29 Z1555 29),Z2574,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5045,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z6810,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1870 u108 108),(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R Z294 u72 72),(R (R Z5227 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R (R Z7199 u16 16) u80 80),Z1307,Z1307⟩,Z2161,Z3158⟩,⟨⟨Z513,Z5476,Z513,Z513⟩,⟨(R Z1439 u60 60),Z7580,(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u45 Z2383 45),Z3563⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5732,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2615 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5085 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1132 88),(R (R Z6886 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z1948,(R u128 Z2880 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5282 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,(R (R Z7402 u16 16) u80 80),Z1348,Z1348⟩,(R Z2212 u44 44),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z550,(R (R Z5539 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1474 29),Z7709,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3645⟩,⟨⟨(R Z934 u81 81),(R (R Z5799 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1750,(R Z2678 u124 124),Z3884⟩⟩,⟨⟨⟨Z177,(R (R Z5135 u60 60) u124 124),Z177,Z177⟩,⟨(R u88 Z1179 88),(R (R Z7020 u44 44) u108 108),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z1975,Z2952⟩,⟨⟨(R u65 Z452 65),Z5323,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z7447 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2302 45),Z3397⟩,⟨⟨Z573,(R (R Z5622 u60 60) u124 124),Z573,Z573⟩,⟨(R u29 Z1507 29),(R (R Z7797 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z3741⟩,⟨⟨Z989,(R (R Z5844 u60 60) u124 124),Z989,Z989⟩,Z1801,Z2751,Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5022,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R (R Z6782 u16 16) u80 80),Z1029,Z1029⟩,Z1848,Z2784⟩,⟨⟨(R u8 Z261 8),Z5197,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z7124,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,(R Z2107 u33 33),(R u63 Z3011 63)⟩,⟨⟨Z501,(R (R Z5415 u60 60) u124 124),Z501,Z501⟩,⟨Z1413,Z7495,Z1413,Z1413⟩,(R u45 Z2339 45),Z3495⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u63 (R u29 Z1566 29) 63),(R u49 Z2586 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5057,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u81 81),Z6830,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u109 Z1906 109),Z2843⟩,⟨⟨(R Z299 u72 72),(R (R Z5239 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,Z7269,Z1327,Z1327⟩,Z2180,(R u128 Z3197 128)⟩,⟨⟨Z524,(R (R Z5484 u39 39) u103 103),Z524,Z524⟩,⟨Z1444,(R (R Z7598 u44 44) u108 108),Z1444,Z1444⟩,(R u45 Z2395 45),Z3582⟩,⟨⟨Z894,(R (R Z5747 u60 60) u124 124),Z894,Z894⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2628,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5095,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1136 88),(R (R Z6936 u16 16) u80 80),(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z1956,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨(R u8 Z366 8),(R (R Z5288 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1353,(R (R Z7412 u16 16) u80 80),Z1353,Z1353⟩,Z2232,Z3323⟩,⟨⟨Z556,(R (R Z5564 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1485 93),(R (R Z7734 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2490 49),Z3672⟩,⟨⟨(R Z962 u17 17),(R (R Z5808 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1755,(R u49 Z2687 49),Z4910⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5146,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1184 88),(R (R Z7061 u44 44) u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2044,Z2965⟩,⟨⟨Z472,(R (R Z5337 u60 60) u124 124),Z472,Z472⟩,⟨Z1392,(R (R Z7455 u16 16) u80 80),Z1392,Z1392⟩,(R u109 Z2314 109),Z3451⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5630 u39 39) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1527 93),(R (R Z7819 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2531 49),Z3760⟩,⟨⟨Z997,(R (R Z5857 u60 60) u124 124),Z997,Z997⟩,(R (R Z1814 u97 97) u103 103),Z2763,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5027,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1033 88),(R (R Z6788 u16 16) u80 80),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1856,(R u63 Z2789 63)⟩,⟨⟨Z267,Z5206,Z267,Z267⟩,⟨(R Z1278 u17 17),Z7148,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u109 Z2121 109),(R Z3023 u60 60)⟩,⟨⟨Z505,(R (R Z5440 u60 60) u124 124),Z505,Z505⟩,⟨Z1418,Z7516,Z1418,Z1418⟩,(R u109 Z2359 109),Z3506⟩,⟨⟨(R Z722 u77 77),(R (R Z5714 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u93 Z1580 93),(R u49 Z2591 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5064,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),Z6835,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1930,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u8 Z308 8),Z5256,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1332,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1332,Z1332⟩,(R Z2185 u108 108),(R u128 Z3304 128)⟩,⟨⟨Z541,Z5492,Z541,Z541⟩,⟨Z1453,Z7620,Z1453,Z1453⟩,(R u109 Z2421 109),Z3613⟩,⟨⟨(R Z907 u17 17),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,(R u128 (R u88 Z1650 88) 128),(R Z2654 u60 60),Z3876⟩⟩,⟨⟨⟨Z141,(R (R Z5107 u39 39) u103 103),Z141,Z141⟩,⟨Z1148,(R (R Z6941 u16 16) u80 80),Z1148,Z1148⟩,Z1966,(R u113 Z2921 113)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5296,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1357,(R (R Z7417 u16 16) u80 80),Z1357,Z1357⟩,(R Z2237 u108 108),Z3333⟩,⟨⟨Z560,Z5579,Z560,Z560⟩,⟨(R u93 Z1493 93),(R (R Z7752 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2508 113),Z3707⟩,⟨⟨Z979,(R (R Z5819 u39 39) u103 103),Z979,Z979⟩,(R Z1761 u97 97),(R u113 Z2726 113),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5162 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1229 88),(R (R Z7074 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u8 Z2048 8),Z2979⟩,⟨⟨Z483,(R (R Z5360 u60 60) u124 124),Z483,Z483⟩,⟨Z1396,(R (R Z7462 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2322 109),Z3456⟩,⟨⟨Z605,Z5654,Z605,Z605⟩,⟨(R u93 Z1531 93),(R (R Z7828 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z3764⟩,⟨⟨Z1004,(R (R Z6716 u16 16) u80 80),Z1004,Z1004⟩,Z1819,Z2771,(R (R Z4963 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5034 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R (R Z6799 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1865 u108 108),(R Z2810 u39 39)⟩,⟨⟨Z290,(R (R Z5214 u39 39) u103 103),Z290,Z290⟩,⟨(R u93 Z1292 93),Z7159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2156,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z509,Z5462,Z509,Z509⟩,⟨Z1425,Z7552,Z1425,Z1425⟩,(R u109 Z2363 109),Z3530⟩,⟨⟨(R Z750 u13 13),Z5723,(R Z750 u13 13),(R Z750 u13 13)⟩,(R u93 Z1591 93),(R u113 Z2605 113),Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5073,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),(R (R Z6856 u44 44) u108 108),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1937,(R u88 Z2873 88)⟩,⟨⟨(R Z347 u72 72),(R (R Z5274 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1343,(R (R Z7370 u44 44) u108 108),Z1343,Z1343⟩,Z2189,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z545,(R (R Z5506 u60 60) u124 124),Z545,Z545⟩,⟨(R Z1464 u124 124),Z7699,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R (R Z2457 u16 16) u44 44),Z3618⟩,⟨⟨(R Z930 u81 81),(R (R Z5786 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1730,Z2670,Z3880⟩⟩,⟨⟨⟨Z161,(R (R Z5124 u60 60) u124 124),Z161,Z161⟩,⟨(R Z1173 u24 24),Z6996,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1971,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5307 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R (R Z7438 u16 16) u80 80),Z1368,Z1368⟩,Z2241,Z3392⟩,⟨⟨Z564,(R (R Z5605 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1503 29),(R (R Z7778 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3719⟩,⟨⟨(R Z984 u81 81),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z1788 u33 33) u39 39),Z2743,(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1236 88),(R (R Z7079 u16 16) u80 80),(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2067,Z2991⟩,⟨⟨Z491,Z5388,Z491,Z491⟩,⟨Z1404,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1404,Z1404⟩,(R u45 Z2331 45),Z3463⟩,⟨⟨(R Z615 u108 108),Z5661,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u93 Z1535 93),(R u113 Z2555 113),Z3771⟩,⟨⟨(R u88 Z1016 88),Z6735,(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1825,Z2776,(R (R Z4994 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5009 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,Z6774,Z1024,Z1024⟩,Z1837,Z2781⟩,⟨⟨(R Z244 u77 77),(R (R Z5187 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z7101,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,(R (R Z2080 u72 72) u103 103),(R Z2996 u124 124)⟩,⟨⟨Z498,Z5410,Z498,Z498⟩,⟨Z1410,(R (R Z7474 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2336 45),Z3489⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5680 u39 39) u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u29 Z1556 29),Z2575,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5051 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z6811 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1871,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R Z295 u72 72),(R (R Z5232 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,Z7240,Z1321,Z1321⟩,Z2170,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z518,(R (R Z5478 u60 60) u124 124),Z518,Z518⟩,⟨Z1440,Z7582,Z1440,Z1440⟩,(R u63 (R u45 Z2385 45) 63),Z3564⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5735 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2616 113),Z3857⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),Z6890,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1950,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨(R u8 Z354 8),Z5283,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1349,(R (R Z7403 u16 16) u80 80),Z1349,Z1349⟩,Z2229,Z3318⟩,⟨⟨Z551,(R (R Z5551 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R Z7716 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u128 Z2469 128),Z3649⟩,⟨⟨Z936,Z5800,Z936,Z936⟩,Z1751,(R Z2679 u124 124),Z3885⟩⟩,⟨⟨⟨Z181,(R (R Z5140 u39 39) u103 103),Z181,Z181⟩,⟨(R u88 Z1180 88),Z7022,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z1976,Z2953⟩,⟨⟨(R Z455 u77 77),(R (R Z5324 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1388,(R (R Z7448 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2303 45),Z3399⟩,⟨⟨Z579,Z5623,Z579,Z579⟩,⟨(R u29 Z1508 29),(R (R Z7799 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2527 49),Z3756⟩,⟨⟨Z991,Z5845,Z991,Z991⟩,Z1811,Z2754,(R (R Z4949 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R (R Z6785 u16 16) u80 80),Z1030,Z1030⟩,Z1850,Z2785⟩,⟨⟨(R u8 Z262 8),(R (R Z5200 u39 39) u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z7130 u44 44) u108 108),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,(R u109 Z2110 109),(R u63 Z3012 63)⟩,⟨⟨Z502,(R (R Z5423 u39 39) u103 103),Z502,Z502⟩,⟨Z1414,Z7496,Z1414,Z1414⟩,(R u109 Z2356 109),Z3498⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5690 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u29 Z1567 29),(R u49 Z2587 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5058,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6831,Z1095,Z1095⟩,(R u109 Z1917 109),Z2846⟩,⟨⟨Z300,(R (R Z5244 u60 60) u124 124),Z300,Z300⟩,⟨Z1328,(R (R Z7294 u16 16) u80 80),Z1328,Z1328⟩,Z2182,(R Z3209 u125 125)⟩,⟨⟨Z525,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z525,Z525⟩,⟨Z1445,(R (R Z7605 u44 44) u108 108),Z1445,Z1445⟩,(R u63 (R u45 Z2398 45) 63),Z3585⟩,⟨⟨Z900,(R (R Z5750 u60 60) u124 124),Z900,Z900⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2647,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1137 88),(R (R Z6937 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z1957,(R u88 Z2885 88)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1354,(R (R Z7414 u16 16) u80 80),Z1354,Z1354⟩,Z2233,Z3325⟩,⟨⟨Z557,(R (R Z5569 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1486 93),(R (R Z7741 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3675⟩,⟨⟨Z967,Z5809,Z967,Z967⟩,Z1756,(R u113 Z2708 113),Z4912⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5154 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1187,Z7064,Z1187,Z1187⟩,(R u8 Z2045 8),Z2966⟩,⟨⟨Z475,(R (R Z5344 u39 39) u103 103),Z475,Z475⟩,⟨Z1393,(R (R Z7456 u16 16) u80 80),Z1393,Z1393⟩,(R u109 Z2315 109),Z3452⟩,⟨⟨Z593,(R (R Z5635 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1528 93),(R (R Z7820 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2532 49),Z3761⟩,⟨⟨Z998,(R (R Z5863 u60 60) u124 124),Z998,Z998⟩,(R Z1815 u97 97),Z2768,(R (R Z4958 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5030 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1034 88),(R (R Z6789 u16 16) u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1857,(R u63 Z2796 63)⟩,⟨⟨Z281,Z5209,Z281,Z281⟩,⟨(R u93 Z1281 93),(R (R Z7152 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2122 109),Z3041⟩,⟨⟨Z506,Z5443,Z506,Z506⟩,⟨Z1419,Z7517,Z1419,Z1419⟩,(R u109 Z2360 109),Z3512⟩,⟨⟨Z724,(R (R Z5717 u39 39) u103 103),Z724,Z724⟩,(R u93 Z1581 93),(R u113 Z2602 113),Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5066,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),Z6840,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1931,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z314,Z5259,Z314,Z314⟩,⟨Z1336,(R (R Z7346 u44 44) u108 108),Z1336,Z1336⟩,(R Z2186 u108 108),(R u128 Z3305 128)⟩,⟨⟨Z542,Z5499,Z542,Z542⟩,⟨Z1456,Z7624,Z1456,Z1456⟩,(R (R Z2433 u103 103) u127 127),Z3614⟩,⟨⟨(R Z908 u17 17),(R (R Z5766 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1712,Z2660,Z3877⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5112 u60 60) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1167,(R (R Z6942 u16 16) u80 80),Z1167,Z1167⟩,Z1967,(R u113 Z2927 113)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5300 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1358,(R (R Z7435 u16 16) u80 80),Z1358,Z1358⟩,(R Z2238 u108 108),Z3337⟩,⟨⟨Z561,(R (R Z5584 u60 60) u124 124),Z561,Z561⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7769 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨Z980,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z980,Z980⟩,(R Z1762 u97 97),(R Z2731 u125 125),Z4922⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5163,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1231 88),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u8 Z2049 8),Z2982⟩,⟨⟨Z486,(R (R Z5365 u39 39) u103 103),Z486,Z486⟩,⟨Z1400,(R (R Z7463 u16 16) u80 80),Z1400,Z1400⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3458⟩,⟨⟨(R Z612 u80 80),(R (R Z5655 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z7830 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2552 113),Z3765⟩,⟨⟨Z1005,Z6720,Z1005,Z1005⟩,Z1821,Z2772,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5038,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),Z6800,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R Z1866 u108 108),Z2817⟩,⟨⟨Z291,Z5218,Z291,Z291⟩,⟨(R u93 Z1293 93),Z7167,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2157 u44 44),(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z510,(R (R Z5465 u39 39) u103 103),Z510,Z510⟩,⟨Z1427,Z7554,Z1427,Z1427⟩,(R u109 Z2364 109),Z3531⟩,⟨⟨Z767,(R (R Z5725 u39 39) u103 103),Z767,Z767⟩,(R u93 Z1593 93),(R u113 Z2612 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5079,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1122 88),(R (R Z6863 u44 44) u108 108),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1940,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5277 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1345,(R (R Z7377 u44 44) u108 108),Z1345,Z1345⟩,Z2205,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z546,(R (R Z5513 u39 39) u103 103),Z546,Z546⟩,⟨(R Z1465 u124 124),Z7700,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3619⟩,⟨⟨(R Z931 u81 81),(R (R Z5789 u39 39) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z1735 u33 33),(R Z2675 u124 124),Z3881⟩⟩,⟨⟨⟨Z165,Z5127,Z165,Z165⟩,⟨(R u88 Z1175 88),(R (R Z7002 u44 44) u108 108),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z1972,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z441 65),Z5308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z7444 u16 16) u80 80),Z1369,Z1369⟩,(R u45 Z2297 45),Z3393⟩,⟨⟨Z565,Z5613,Z565,Z565⟩,⟨(R u29 Z1504 29),(R (R Z7779 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2522,Z3722⟩,⟨⟨(R Z985 u81 81),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1789 u33 33),Z2748,Z4935⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5175 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1238 88),Z7082,(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2068,Z2992⟩,⟨⟨Z492,(R (R Z5393 u39 39) u103 103),Z492,Z492⟩,⟨Z1406,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1406,Z1406⟩,(R u45 Z2332 45),Z3464⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5669 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u93 Z1536 93),(R u113 Z2556 113),Z3773⟩,⟨⟨(R u88 Z1020 88),Z6737,(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1828,Z2777,(R (R Z4999 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5010,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1027 88),(R (R Z6779 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1845,Z2782⟩,⟨⟨Z247,Z5188,Z247,Z247⟩,⟨(R u88 (R Z1250 u72 72) 88),Z7103,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R (R Z2081 u72 72) u103 103),(R Z2998 u124 124)⟩,⟨⟨Z499,(R (R Z5412 u60 60) u124 124),Z499,Z499⟩,⟨Z1411,Z7490,Z1411,Z1411⟩,(R u45 Z2337 45),Z3491⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5681 u39 39) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u63 (R u29 Z1557 29) 63),(R u49 Z2576 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z6812,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z1894 u33 33) u39 39),Z2840⟩,⟨⟨(R Z296 u72 72),Z5237,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,(R (R Z7258 u44 44) u108 108),Z1322,Z1322⟩,Z2171,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z519,Z5479,Z519,Z519⟩,⟨Z1441,Z7583,Z1441,Z1441⟩,(R u45 Z2386 45),Z3566⟩,⟨⟨(R Z776 u77 77),Z5736,(R Z776 u77 77),(R Z776 u77 77)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2617 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5093,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R (R Z6925 u44 44) u108 108),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z1951,(R u88 Z2882 88)⟩,⟨⟨(R u8 Z357 8),(R (R Z5285 u39 39) u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1350,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1350,Z1350⟩,Z2230,Z3319⟩,⟨⟨Z554,(R (R Z5562 u39 39) u103 103),Z554,Z554⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7718,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u128 Z2475 128),Z3651⟩,⟨⟨(R Z959 u17 17),(R (R Z5804 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1752,(R Z2680 u124 124),Z3886⟩⟩,⟨⟨⟨Z182,Z5141,Z182,Z182⟩,⟨(R u88 Z1181 88),Z7049,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2030,Z2963⟩,⟨⟨Z459,Z5325,Z459,Z459⟩,⟨Z1389,(R (R Z7453 u16 16) u80 80),Z1389,Z1389⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3417⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5628 u39 39) u103 103),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1509 29),(R (R Z7800 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2528 49),Z3758⟩,⟨⟨Z992,(R (R Z5847 u60 60) u124 124),Z992,Z992⟩,(R (R Z1812 u97 97) u103 103),Z2755,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5025,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1031,Z1031⟩,Z1851,Z2786⟩,⟨⟨(R u8 Z263 8),Z5204,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1254,(R (R Z7138 u44 44) u108 108),Z1254,Z1254⟩,(R u109 Z2115 109),(R u63 Z3016 63)⟩,⟨⟨Z503,(R (R Z5428 u60 60) u124 124),Z503,Z503⟩,⟨Z1415,Z7498,Z1415,Z1415⟩,(R u109 Z2357 109),Z3500⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5702 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u63 (R u29 Z1568 29) 63),(R u49 Z2588 49),Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5061,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z6833,Z1105,Z1105⟩,(R (R Z1920 u97 97) u103 103),Z2852⟩,⟨⟨(R u8 Z302 8),Z5254,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1329,(R (R Z7296 u16 16) u80 80),Z1329,Z1329⟩,(R Z2183 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z531,(R (R Z5486 u39 39) u103 103),Z531,Z531⟩,⟨Z1447,(R (R Z7612 u44 44) u108 108),Z1447,Z1447⟩,(R u109 Z2409 109),Z3589⟩,⟨⟨Z901,(R (R Z5758 u60 60) u124 124),Z901,Z901⟩,(R u128 (R u88 Z1641 88) 128),(R Z2652 u60 60),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5099 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z6938 u16 16) u80 80),Z1140,Z1140⟩,Z1962,(R u128 (R u88 Z2886 88) 128)⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z5290 u39 39) u103 103),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1355,(R (R Z7415 u16 16) u80 80),Z1355,Z1355⟩,Z2235,Z3327⟩,⟨⟨Z558,(R (R Z5574 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1489 93),(R (R Z7748 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),Z3691⟩,⟨⟨Z970,(R (R Z5811 u60 60) u124 124),Z970,Z970⟩,(R Z1759 u97 97),(R u113 Z2713 113),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5157 u39 39) u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1200,(R (R Z7069 u16 16) u80 80),Z1200,Z1200⟩,(R u8 Z2046 8),(R Z2970 u60 60)⟩,⟨⟨Z478,(R (R Z5349 u60 60) u124 124),Z478,Z478⟩,⟨Z1394,(R (R Z7457 u16 16) u80 80),Z1394,Z1394⟩,(R u109 Z2318 109),Z3454⟩,⟨⟨Z594,(R (R Z5647 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1529 93),(R (R Z7821 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2549 113),Z3762⟩,⟨⟨Z999,Z5864,Z999,Z999⟩,(R (R Z1817 u97 97) u103 103),Z2769,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5032 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,Z6793,Z1035,Z1035⟩,Z1860,(R u63 Z2802 63)⟩,⟨⟨Z282,Z5211,Z282,Z282⟩,⟨(R u93 Z1286 93),(R (R Z7154 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2133 u97 97),Z3045⟩,⟨⟨Z507,(R (R Z5451 u60 60) u124 124),Z507,Z507⟩,⟨Z1421,Z7519,Z1421,Z1421⟩,(R u109 Z2361 109),Z3527⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5721,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u93 Z1582 93),(R u113 Z2603 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5070 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),(R (R Z6841 u44 44) u108 108),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1934,Z2867⟩,⟨⟨Z340,Z5261,Z340,Z340⟩,⟨Z1337,(R (R Z7355 u44 44) u108 108),Z1337,Z1337⟩,Z2187,(R u128 Z3306 128)⟩,⟨⟨Z543,(R (R Z5500 u60 60) u124 124),Z543,Z543⟩,⟨(R Z1461 u124 124),Z7697,(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2435,Z3615⟩,⟨⟨Z920,(R (R Z5776 u60 60) u124 124),Z920,Z920⟩,Z1723,Z2664,Z3878⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5117,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1171 u24 24),Z6966,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1968,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z5304 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R (R Z7436 u16 16) u80 80),Z1359,Z1359⟩,(R Z2239 u108 108),Z3339⟩,⟨⟨Z562,(R (R Z5595 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1501 29),(R (R Z7776 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),Z3710⟩,⟨⟨Z981,(R (R Z5821 u39 39) u103 103),Z981,Z981⟩,(R Z1763 u97 97),Z2734,Z4928⟩⟩,⟨⟨⟨Z194,(R (R Z5165 u39 39) u103 103),Z194,Z194⟩,⟨(R u88 Z1232 88),(R (R Z7077 u16 16) u80 80),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u8 Z2050 8),Z2989⟩,⟨⟨Z488,(R (R Z5370 u60 60) u124 124),Z488,Z488⟩,⟨Z1401,(R (R Z7464 u16 16) u80 80),Z1401,Z1401⟩,Z2329,Z3460⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5656,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z7834,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2553 113),Z3767⟩,⟨⟨Z1009,(R (R Z6733 u16 16) u80 80),Z1009,Z1009⟩,Z1822,Z2774,(R (R Z4988 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5040,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z6801,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1868 u108 108),Z2820⟩,⟨⟨Z292,(R (R Z5219 u60 60) u124 124),Z292,Z292⟩,⟨(R u93 Z1299 93),Z7168,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2158 u44 44),(R Z3049 u124 124)⟩,⟨⟨Z511,(R (R Z5470 u60 60) u124 124),Z511,Z511⟩,⟨Z1430,Z7558,Z1430,Z1430⟩,(R u109 Z2365 109),Z3540⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1604 u127 127),(R u113 Z2613 113),Z3850⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5080 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),(R (R Z6866 u44 44) u108 108),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1943,(R u128 Z2877 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5278,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1346,(R (R Z7398 u16 16) u80 80),Z1346,Z1346⟩,Z2209,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z547,Z5521,Z547,Z547⟩,⟨(R u29 Z1468 29),Z7701,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2459 u16 16) u64 64),Z3620⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1737 u33 33),(R Z2676 u124 124),Z3882⟩⟩,⟨⟨⟨Z175,(R (R Z5130 u39 39) u103 103),Z175,Z175⟩,⟨(R u88 Z1177 88),Z7004,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z1973,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z446 65),(R (R Z5310 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z7445 u16 16) u80 80),Z1370,Z1370⟩,(R u45 Z2298 45),Z3394⟩,⟨⟨Z567,(R (R Z5614 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1505 29),(R (R Z7780 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2523 49),Z3733⟩,⟨⟨(R Z986 u81 81),(R (R Z5833 u39 39) u103 103),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1799,Z2749,Z4937⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5176,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1240 88),Z7089,(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2070,(R Z2993 u124 124)⟩,⟨⟨Z495,(R (R (R (R Z5394 u39 39) u60 60) u103 103) u124 124),Z495,Z495⟩,⟨Z1407,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1407,Z1407⟩,(R u45 Z2333 45),Z3465⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5673,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1553,(R u113 Z2557 113),Z3774⟩,⟨⟨(R u88 Z1021 88),Z6742,(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1830,Z2778,Z5000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23081 ok23081)
